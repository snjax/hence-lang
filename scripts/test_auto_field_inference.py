"""Compile sum-constrained field updates and compare with explicit transfers."""
import argparse
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, auto, sample, trial

from verify_auto import ROOT, literal, parse
sys.path.insert(0, str(ROOT))
from backend.auto import compile_ast


EXPLICIT = b"""contract Totals {
  entity Wallet(owner: address) { balance: Nat }
  state supply: Nat
  invariant sum(Wallet.balance) = supply

  external earn(amount: Nat) {
    let src = Wallet(msg.sender)
    require amount <= (2^256 - 1) - supply
    supply += amount
    src.balance += amount
  }

  external transfer(to: Wallet, amount: Nat) {
    let src = Wallet(msg.sender)
    require amount <= src.balance
    src.balance -= amount
    to.balance += amount
  }
}
"""


def split_gas(rpc, isolated, creation, runtime):
    """One deployment and four successive pay calls per owner partition."""
    from auto_tune import GAS, send
    accounts = rpc.call("eth_accounts")[:3]
    tx = {"gas": hex(GAS), "from": accounts[0]}
    paid = {}
    paid["deploy"], address, receipt = send(rpc, {**tx, "data": "0x" + creation.hex()})
    assert receipt == dict(result="success", output="0x" + runtime.hex(), logs=[])
    assert rpc.call("eth_getCode", address, "latest") == receipt["output"]

    def balances():
        return [int(rpc.call("eth_getStorageAt", address, hex((1 << 160) + int(account, 16)), "latest"), 16)
                for account in accounts]

    partitions = (("distinct", 1, 2), ("sender=to", 0, 2), ("sender=ref", 1, 0),
                  ("to=ref", 1, 1), ("all equal", 0, 0))
    # Debit checks use the entry balance even if a credit cancels a debit
    # or the sum would wrap a word. The zero call follows the successful pay.
    calls = (("insufficient", 1_000_000, 1), ("overflow", 1, 2**256-1),
             ("success", 7, 2), ("zero", 0, 0))
    for label, to, ref in partitions:
        with isolated(rpc):
            expected = [1_000_000, 0, 0]
            assert balances() == expected
            for case, amount, fee in calls:
                args = (int(accounts[to], 16), int(accounts[ref], 16), amount, fee)
                data = "0xdd9a76ff" + "".join(f"{x:064x}" for x in args)
                name = f"{label}/{case}"
                paid[name], _, receipt = send(rpc, {**tx, "to": address, "data": data})
                ok = amount + fee <= expected[0]
                if ok:
                    expected[0] -= amount + fee
                    expected[to] += amount
                    expected[ref] += fee
                assert receipt == dict(result="success" if ok else "revert", output="0x", logs=[]), (name, receipt)
                actual = balances()
                assert actual == expected, (name, args, actual, expected)
    return paid


def check_split(baseline, candidate):
    """Compare two (creation, runtime) pairs using full transaction receipts."""
    from auto_tune import sandbox
    with sandbox() as (rpc, isolated, node):
        with isolated(rpc):
            before = split_gas(rpc, isolated, *baseline)
        with isolated(rpc):
            after = split_gas(rpc, isolated, *candidate)
    assert before.keys() == after.keys() and len(before) == 21
    print(f"SplitPay on Anvil ({node['hardfork']})")
    print(f"{'Transaction':<26} {'Baseline':>10} {'Candidate':>10} {'Gas saved':>10}")
    for case, old in before.items():
        print(f"{case:<26} {old:>10} {after[case]:>10} {old-after[case]:>10}", flush=True)
    return before, after


def certified_split(folder, *, fast_guards):
    source = ROOT / "examples/auto/SplitPay.hence"
    auto.build(source, folder, fast_guards=fast_guards)
    return literal(folder, "creation.hex", 49152), literal(folder, "runtime.hex", 24576)


def main(anvil=False):
    inferred = EXPLICIT.replace(b"src.balance += amount", b"src.balance = ?")
    credit = inferred.replace(b"to.balance += amount", b"to.balance = ?")
    debit = inferred.replace(b"src.balance -= amount", b"src.balance = ?")
    explicit = compile_ast(parse(EXPLICIT))
    # Compare the entire dispatch, including distinct and equal owner arms.
    for source in (credit, debit, credit.replace(b"balance", b"points").replace(b"supply", b"issued")):
        image = compile_ast(parse(source))
        assert image.runtime == explicit.runtime
    # A change in the total can also scale a mint.
    scaled = (EXPLICIT.replace(b"= supply\n", b"= supply * 2\n  invariant supply <= 2^255 - 1\n")
              .replace(b"2^256", b"2^255")
              .replace(b"src.balance += amount", b"src.balance += amount * 2"))
    minted = scaled.replace(b"src.balance += amount * 2", b"src.balance = ?")
    assert compile_ast(parse(minted)).runtime == compile_ast(parse(scaled)).runtime
    for source in (
        credit.replace(b"invariant sum(Wallet.balance) = supply", b""),
        credit.replace(b"src.balance -= amount", b"src.balance = ?"),
        credit.replace(b"balance: Nat", b"balance: Nat held: Nat").replace(b"to.balance", b"to.held"),
    ):
        parsed = parse(source)
        try:
            compile_ast(parsed)
        except ValueError as ex:
            if "no independent affine equation" not in str(ex):
                raise
        else:
            raise AssertionError(f"underdetermined field compiled: {source!r}")
    print(f"Both inferred transfers match all {len(explicit.runtime)} bytes. Ambiguous updates rejected.")

    def implicit(raw):
        return raw.replace(b"    require amount <= src.balance\n", b"")

    def drop_self_guard(image):
        # Turn balance < amount into balance < balance on the self branch.
        # Keep lengths, gas, addresses and the other branch unchanged.
        rt = image.runtime
        guard = bytes.fromhex("6024358110")
        assert rt.count(guard) == 1
        image.runtime = rt.replace(guard, bytes.fromhex("6024358010"))

    def reverse_shared_guard(image):
        # Check fee against the first debit remainder with LT instead of
        # GT. This mutates both success and denial paths at the same PC.
        fee = bytes.fromhex("6064351160")
        assert image.runtime.count(fee) == 1
        image.runtime = image.runtime.replace(fee, bytes.fromhex("6064351060"))

    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        for label, source in (("credit", credit), ("debit", debit)):
            assert trial(base / label, label, source).runtime == explicit.runtime
        no_guard = trial(base / "implicit", "Implicit solvency", implicit(credit))
        assert no_guard.runtime == compile_ast(parse(implicit(EXPLICIT))).runtime
        trial(base / "stale", "Omitted self-transfer solvency", implicit(credit),
              reject=True, fault=drop_self_guard)
        trial(base / "double", "Twice the scalar supply", minted.replace(
            b"to.balance += amount", b"to.balance = ?"))
        reserve = sample("Reservations")
        actual = trial(base / "reserve", "Two totals and a combined limit", reserve)
        assert actual.runtime == compile_ast(parse(reserve.replace(b"u.held = ?", b"u.held += amount"))).runtime
        trial(base / "fixed", "Fixed supply with event and error", sample("FixedUnits"))
        split = sample("SplitPay")
        candidate = certified_split(base / "split", fast_guards=True)
        direct = split.replace(b"to.balance = ?", b"to.balance += amount")
        assert candidate[1] == compile_ast(parse(direct)).runtime
        early = (split.replace(b"    to.balance = ?\n", b"")
                 .replace(b"    u.balance -= amount", b"    to.balance = ?\n    u.balance -= amount"))
        assert early != split
        assert trial(base / "early", "Credit specified before both debits", early).runtime == candidate[1]
        trial(base / "fault", "Reversed shared debit comparison", split,
              reject=True, fault=reverse_shared_guard)
        # A shorter method puts the shared rollback block after the body.
        single = (direct.replace(b"referrer: Wallet, ", b"")
                  .replace(b"referrer.balance", b"to.balance"))
        trial(base / "single", "Two debits with one recipient", single)
        baseline = certified_split(base / "baseline", fast_guards=False)
        assert all(len(new) < len(old) for old, new in zip(baseline, candidate))
        if anvil:
            before, after = check_split(baseline, candidate)
            assert all(after[name] <= gas for name, gas in before.items())
            assert after["deploy"] < before["deploy"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--anvil", action="store_true")
    main(parser.parse_args().anvil)
