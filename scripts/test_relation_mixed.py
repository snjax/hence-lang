"""Full source, constructor, runtime and replay for indexed rights plus ordinary balances."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
import auto_relation
from test_hence import run
from test_relation_runtime import charges
from test_source_book import SOURCE, check_chain


def plain():
    """The highest stored value now decreases like every other allowance."""
    source = SOURCE.read_text()
    before = "if limit(owner, spender) != 2^256 - 1 {\n      limit(owner, spender) -= amount\n    }"
    assert before in source
    return (source.replace(before, "limit(owner, spender) -= amount")
            .replace("limit", "quota").replace("transfer(", "send(").replace("Token", "Plain"))


def scalar_history(folder, source, package):
    """Check one source proof on the exact indexed deployment without changing its text."""
    output = folder / "Supply.lean"
    claim = ("prove", source, "--constant", "supply", "--out", output)
    run(folder, *claim, contains="preserves supply")
    saved = output.read_bytes()
    assert b"Hence.DSL.Property.Relation" in saved
    assert not any(prefix in saved for prefix in (b"Hence.EVM.", b"Hence.IR.", b"Hence.World."))
    run(folder, *claim, "--check", "--package", package, contains="every finite run")
    assert output.read_bytes() == saved


def changed_measure(folder):
    source = folder / "Grants.hence"
    source.write_text("""contract Grants {
  entity Party(owner: address) { credit: UInt }
  relation debt(Party, Party): UInt
  state issued: UInt
  constructor(seed: UInt) {
    let p = Party(msg.sender)
    p.credit = seed
    issued = seed
  }
  external authorize(dst: Party, qty: UInt) {
    let p = Party(msg.sender)
    debt(p, dst) = qty
    issued += qty
    return true
  }
}
""")
    run(folder, "prove", source, "--nondecreasing", "issued", contains="preserves or increases issued")
    out = folder / "False.lean"
    run(folder, "prove", source, "--constant", "issued", "--out", out,
        success=False, contains="omega could not prove")
    assert not out.exists()


def exhaustion(package):
    """Seed the counter in a local node so the next approval uses the last ID."""
    from allowance_fixture import chain, create, encode, hexfile, signature, word
    abi = json.loads((package / "abi.json").read_bytes())
    with chain.anvil() as rpc:
        owner, spender, other = rpc.call("eth_accounts")[:3]
        tags = {e["name"]: rpc.keccak(signature(e).encode()) for e in abi if "name" in e}
        init = hexfile(package / "creation.hex") + bytes.fromhex(word(100))
        dst = create(rpc, owner, hexfile(package / "runtime.hex"), init)

        def tx(user, name, *args):
            return {"from": user, "to": dst, "gas": hex(500000), "data": tags[name][:10] + encode(args)}

        def view(name, *args):
            ok, data = rpc.query(tx(owner, name, *args))
            assert ok
            return int(data, 16)

        def write(actor, name, *args, success=True):
            call = tx(actor, name, *args)
            assert rpc.query(call) == (success, "0x" + (word(1) if success else ""))
            receipt = rpc.send(call)
            assert receipt["status"] == hex(int(success))
            assert len(receipt["logs"]) == int(success)

        cap = auto_relation.MAX_CAPACITY
        counter = "0x" + word(2**255 - 1)
        rpc.call("anvil_setStorageAt", dst, counter, "0x" + word(cap - 1))
        write(owner, "approve", spender, 120)
        assert int(rpc.call("eth_getStorageAt", dst, counter, "latest"), 16) == cap
        write(owner, "approve", other, 9, success=False)
        write(owner, "approve", other, 0)
        write(other, "transferFrom", owner, owner, 0)
        write(spender, "transferFrom", owner, other, 101, success=False)
        assert view("allowance", owner, spender) == 120
        assert view("balanceOf", owner) == 100 and view("balanceOf", other) == 0
        write(spender, "transferFrom", owner, owner, 10)
        assert view("allowance", owner, spender) == 110 and view("balanceOf", owner) == 100
        write(owner, "approve", spender, 40)
        write(spender, "transferFrom", owner, other, 35)
        assert view("allowance", owner, spender) == 5 and view("allowance", owner, other) == 0
        assert view("balanceOf", owner) == 65 and view("balanceOf", other) == 35
        assert view("totalSupply") == 100
        print("Last ID, rollback after debit, old and zero allowances passed on Cancun.", flush=True)


def controls(folder, package):
    replay = ("verify", SOURCE, package, "--engine", "auto", "--trust", "native")
    plan = package / "plan.json"
    settings = json.loads(plan.read_bytes())
    assert settings["banks"] == ["balance"] and settings["slots"] == {"supply": 0}
    assert settings["relation"] == "limit" and settings["capacity"] == auto_relation.MAX_CAPACITY
    for update in ({"relation": "wrong"}, {"capacity": 2}, {"banks": ["limit"]}):
        plan.write_bytes(auto.checker.obj(settings | update))
        run(folder, *replay, success=False, contains="invalid indexed Auto layout or capacity")
    plan.write_bytes(auto.checker.obj(settings))
    proof = package / "AutoProof.lean"
    original = proof.read_bytes()
    marker = folder / "executed"
    proof.write_bytes(original + f'#eval IO.FS.writeFile "{marker}" "unsafe"\n'.encode())
    run(folder, *replay, success=False, contains="proof differs")
    assert not marker.exists()
    proof.write_bytes(original)
    wrong = folder / "Wrong.hence"
    wrong.write_text(plain())
    run(folder, "verify", wrong, *replay[2:], success=False, contains="source mismatch")
    for guard in ("limit(spender, owner) != 2^256 - 1", "limit(owner, spender) != 2^256 - 2"):
        wrong.write_text(SOURCE.read_text().replace("limit(owner, spender) != 2^256 - 1", guard))
        run(folder, "build", wrong, folder / "bad", "--engine", "auto", success=False,
            contains="skip only the maximum")
    run(folder, *replay, "--auto-pack", success=False, contains="indexed Auto")
    charges(package, join=True)


def exercise(folder, anvil):
    package = folder / "Token"
    run(folder, "explain", SOURCE, contains="The verifier checks constructor, getter and writer bodies")
    args = (SOURCE, package, "--engine", "auto", "--trust", "native")
    log = run(folder, "build", *args, "--qualify", contains="Verified Token")
    paths = folder / "entries.json"
    witness = json.loads(next(s for s in log.splitlines() if s.startswith("Entry coverage  ")).split("  ", 1)[1])["witness"]
    assert len(witness["paths"]) == 6
    assert [s[0] for s in witness["paths"]["transferFrom"]] == ["approve", "transferFrom"]
    paths.write_text(json.dumps(witness))
    log = run(folder, "verify", *args, "--paths", paths, "--gas", contains="Verified Token")
    record = json.loads(next(s for s in log.splitlines() if s.startswith("Conformance  ")).split(None, 1)[1])
    assert record["profile"] == "auto-relation-batch-gas"
    assert record["obligations"]["fundedOutcome"]["methods"]["transferFrom"] == 80341
    assert record["obligations"]["creationBudget"]["inputs"] == 1
    assert record["obligations"]["reachableEntries"]["steps"]["transferFrom"] == 2
    del witness["paths"]["transferFrom"][0]
    paths.write_text(json.dumps(witness))
    run(folder, "verify", *args, "--paths", paths, success=False,
        contains="could not certify entry path for transferFrom")
    print("Indexed constructor, conservation, unlimited debit and native replay passed.", flush=True)
    controls(folder, package)
    if anvil:
        check_chain(package)
        exhaustion(package)
    source = folder / "Plain.hence"
    source.write_text(plain())
    package = folder / "Plain"
    args = (source, package, "--engine", "auto")
    run(folder, "build", *args, contains="Verified Plain")
    run(folder, "verify", *args, contains="Verified Plain")
    assert not (package / "trust.json").exists()
    scalar_history(folder, source, package)
    changed_measure(folder)
    if anvil:
        check_chain(package, transfer="send", unlimited=False)
    print("Renamed relation and unconditional debit passed strict replay.", flush=True)

    # A grant still changes storage when its continuation only returns true.
    source = folder / "Credits.hence"
    source.write_text("""contract Credits {
  entity Party(owner: address) { units: UInt }
  relation consent(Party, Party): UInt

  constructor(initial: UInt) {
    let p = Party(msg.sender)
    p.units = initial
  }

  external view amount(p: Party) = p.units
  external view grant(p: Party, q: Party) = consent(p, q)
  external write(p: Party, q: Party, n: UInt) {
    consent(p, q) = n
    return true
  }

  external use(p: Party, n: UInt) {
    let q = Party(msg.sender)
    consent(p, q) -= n
    p.units -= n
    return true
  }
}
""")
    run(folder, "build", source, folder / "Credits", "--engine", "auto", contains="Verified Credits")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--anvil", action="store_true", help="exercise the verified packages on Cancun")
    with TemporaryDirectory() as folder:
        exercise(Path(folder), parser.parse_args().anvil)
