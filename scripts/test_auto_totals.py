"""Conservation across issuance, mint, burn and transfers with arbitrary owners."""
import argparse
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import auto
import lake_build
from test_auto import trial
import verify_auto as check


TOTAL = b"  invariant sum(Wallet.balance) = supply\n"
ISSUE = 10**24


def images(path):
    return check.literal(path, "creation.hex", 49152), check.literal(path, "runtime.hex", 24576)


def unbalanced(base, raw):
    # Retain the constructor and both views. Removing mint and transfer
    # isolates conservation from the upper bounds those credits also need.
    before, actions = raw.split(b"  external mint")
    burn = actions.split(b"  external burn")[1].split(b"  external transfer")[0]
    assert burn.count(b"    supply -= amount\n") == 1
    broken = before + b"  external burn" + burn.replace(b"    supply -= amount\n", b"") + b"}\n"
    plain, checked = base / "plainBurn", base / "checkedBurn"
    trial(plain, "Debit without reducing supply, no invariant", broken.replace(TOTAL, b""))
    checked.mkdir()
    data = check.parse(broken)
    auto.prepare(checked, broken, data)
    assert images(checked) == images(plain)
    reject_at(checked, broken, data, "have agree :", "have conserved0 : FieldTotal", "rw [agree]")
    print("The same burn bytecode fails the sum check", flush=True)


def reject_at(checked, broken, data, obligation, context, following):
    _, _, proof, _ = check.evidence(checked, broken, data, create=True)
    result = lake_build.run(check.ROOT, "env", "lean", "--trust=0", str(checked / "AutoProof.lean"),
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    # A generator crash or an unrelated Lean failure must not count as a rejection.
    errors = re.findall(r"AutoProof\.lean:(\d+):\d+: error: (.*)", result.stdout)
    assert result.returncode == 1 and len(errors) == 1, result.stdout
    (line, reason), = errors
    lines = proof.decode().splitlines()
    prefix = "\n".join(lines[:int(line)])
    assert "omega could not prove" in reason and "theorem runtime" not in prefix, result.stdout
    assert prefix.rfind(obligation) > prefix.rfind(context) >= 0
    assert lines[int(line)].strip().startswith(following), result.stdout


def untouched(base):
    # The second sum starts empty. A view and a withdrawal from another
    # bank must preserve it for every owner, including absent addresses.
    source = (check.ROOT / "examples/auto/Reservations.hence").read_bytes()
    header = source.split(b"  external reserve(")[0]
    header = header.replace(b"  invariant reserved + available == 100\n", b"")
    raw = header + b"""  external view heldOf(who: Member) = who.held
  external withdraw(amount: Nat) {
    let u = Member(msg.sender)
    u.free -= amount
    available -= amount
  }
}
"""
    path = base / "untouched"
    trial(path, "Withdraw while preserving a second bank", raw)
    proof = (path / "AutoProof.lean").read_text()
    view, rest = proof.split("theorem arm0 :", 1)
    assert "exact sum1" in view and "FieldTotal.update" not in view.split("theorem obligation0_")[1]
    assert 'have frame : ∀ a, result (.field "held" a) = state layout s' in rest
    # The old support alone cannot justify a new right hand side.
    broken = raw.replace(b"    available -= amount", b"    available -= amount\n    reserved = amount")
    checked = base / "wrongTotal"
    checked.mkdir()
    data = check.parse(broken)
    auto.prepare(checked, broken, data)
    reject_at(checked, broken, data, "have unchanged :", "have conserved1 : FieldTotal",
              'change FieldTotal result "held"')
    print("Lean rejects a scalar-only change to the sum", flush=True)


def transactions(rpc, creation, runtime):
    from auto_tune import GAS, send
    alice, bob = rpc.call("eth_accounts")[:2]
    tx = dict(gas=hex(GAS))
    cost, address, receipt = send(rpc, {**tx, "from": alice, "data": "0x" + creation.hex()})
    assert receipt == dict(result="success", output="0x"+runtime.hex(), logs=[])
    paid = {"deploy": cost}

    def call(name, sender, selector, *args, expected=None):
        data = "0x" + selector + "".join(f"{arg:064x}" for arg in args)
        gas, _, result = send(rpc, {**tx, "from": sender, "to": address, "data": data})
        output = "0x" if expected is None else f"0x{expected:064x}"
        assert result == dict(result="success", output=output, logs=[]), (name, result)
        paid[name] = gas

    call("initialSupply", alice, "18160ddd", expected=ISSUE)
    call("initialBalance", alice, "70a08231", int(alice, 16), expected=ISSUE)
    call("mint", alice, "a0712d68", 17)
    call("transfer", alice, "a9059cbb", int(bob, 16), 9, expected=1)
    call("self", bob, "a9059cbb", int(bob, 16), 3, expected=1)
    call("burn", bob, "42966c68", 5)
    # A larger debit is below total supply but exceeds this owner's balance.
    # The implicit field guard still rejects it before any state can survive.
    data = "0x42966c68" + f"{5:064x}"
    gas, _, receipt = send(rpc, {**tx, "from": bob, "to": address, "data": data})
    assert receipt == dict(result="revert", output="0x", logs=[]), receipt
    paid["insufficient"] = gas
    call("totalSupply", alice, "18160ddd", expected=ISSUE+12)
    call("alice", alice, "70a08231", int(alice, 16), expected=ISSUE+8)
    call("bob", alice, "70a08231", int(bob, 16), expected=4)
    return paid


def main(anvil):
    check.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=check.WORK) as tmp:
        base = Path(tmp)
        source = check.ROOT / "examples/auto/Shares.hence"
        raw = source.read_bytes()
        assert raw.count(TOTAL) == 1
        package = auto.build(source, base / "Shares")
        check.verify(source, package)
        # Only compare the compiler output here. Without the invariant the
        # credit operations also lose their proof of word representability.
        plain = base / "plain"
        plain.mkdir()
        stripped = raw.replace(TOTAL, b"")
        auto.prepare(plain, stripped, check.parse(stripped))
        # Disabling guard elimination keeps the same two debit tests.
        baseline = base / "baseline"
        baseline.mkdir()
        auto.prepare(baseline, raw, check.parse(raw), fast_guards=False)
        assert images(baseline) == images(plain)
        before, after = [tuple(map(len, images(d))) for d in (baseline, package)]
        assert all(a < b for a, b in zip(after, before))
        print("Guard elimination, creation/runtime bytes", before, "->", after, flush=True)
        if anvil:
            from auto_tune import sandbox
            with sandbox() as (rpc, isolated, _):
                with isolated(rpc):
                    paid = transactions(rpc, *images(package))
                with isolated(rpc):
                    old = transactions(rpc, *images(baseline))
                assert old.keys() == paid.keys()
                assert all(paid[k] <= old[k] for k in paid)
                assert paid["deploy"] < old["deploy"] and paid["burn"] < old["burn"]
                print("Cancun gas", paid, "savings", {k: old[k] - paid[k] for k in paid}, flush=True)
        unbalanced(base, raw)
        untouched(base)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--anvil", action="store_true", help="measure gas on the pinned Cancun node")
    main(cli.parse_args().anvil)
