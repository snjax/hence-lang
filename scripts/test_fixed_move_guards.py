"""Guarded transfers must check the caller before any credit, including aliases."""
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, execute, hexfile, word
import fixed_certify
import fixed_views as compiler
from test_fixed_views import priced


def exercise(rpc, package, *, typed):
    alice, bob = rpc.call("eth_accounts")[:2]
    runtime, boot = (hexfile(package / f"{name}.hex") for name in ("runtime", "creation"))
    base = {"from": alice, "gas": hex(500000)}
    init = execute(rpc, dict(base, data="0x" + boot.hex() + word(12)), (True, "0x" + runtime.hex()))
    base["to"] = init["contractAddress"]

    def payload(signature, *args):
        return rpc.keccak(signature.encode())[:10] + "".join(map(word, args))

    def balances(a, b):
        for who, n in ((alice, a), (bob, b)):
            read = payload("balanceOf(address)", who)
            assert rpc.query(dict(base, data=read)) == (True, "0x" + word(n))
        assert rpc.query(dict(base, data=payload("totalSupply()"))) == (True, "0x" + word(a + b))

    def move(src, dst, n, *, insufficient=None, malformed=False):
        data = payload("transfer(address,uint256)", dst, n)
        tx = dict(base, data=data, **{"from": src})
        if malformed or insufficient is not None:
            reason = (payload("Insufficient(address,uint256,uint256)", src, insufficient, n)
                      if typed and not malformed else "0x")
            execute(rpc, tx, (False, reason))
            return
        assert rpc.query(tx) == (True, "0x" + word(1))
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1"
        log, = receipt["logs"]
        assert log["address"] == base["to"] and log["data"] == "0x" + word(n)
        assert log["topics"] == [rpc.keccak(b"Transfer(address,address,uint256)"),
                                 "0x" + word(src), "0x" + word(dst)]

    balances(12, 0)
    move(alice, alice, 12)
    balances(12, 0)
    move(alice, alice, 13, insufficient=12)
    move(bob, alice, 1, insufficient=0)
    move(bob, int(alice, 16) + 2**160, 1, malformed=True)
    move(bob, bob, 0)
    balances(12, 0)
    move(alice, bob, 7)
    balances(5, 7)
    move(alice, bob, 6, insufficient=5)
    move(bob, bob, 7)
    balances(5, 7)
    move(bob, alice, 7)
    balances(12, 0)
    print("Verified transfer and self-transfer on Anvil, typed =", typed, flush=True)


def reject_wrong_balance(src, package):
    # Modify the untrusted plan before compilation and bytecode lifting.
    source = compiler.prelude(src)
    plans = compiler.propose(source, src.stem)
    row = plans[2].rows["transfer"]
    available = row["errors"]["0"]["args"][1]
    assert available[0] == "slot"
    available[1] = compiler.fixed_updates.BookSlot(row["moveBase"], 0)
    wrong = compiler.generate_package("build", src, None, "native", src.read_text(),
                                      proposal=compiler.Proposal(src.stem, source, plans))
    assert wrong["runtime.hex"] != (package / "runtime.hex").read_text()
    assert wrong["abi.json"] == (package / "abi.json").read_text()
    try:
        compiler.replay(wrong, "native")
    except SystemExit as exc:
        errors = re.findall(r"(\w+\.lean):(\d+):\d+: error", str(exc))
        lines = wrong["Certificate.lean"].splitlines()
        if not errors or any(module != "Certificate.lean" or "replay_sequence_errors" not in lines[int(n)-1]
                             for module, n in errors):
            raise
        print("Rejected a balance read from the wrong account", flush=True)
    else:
        raise AssertionError("accepted a recipient balance instead of the sender balance")


def guarded_token(name, *, typed):
    error = "Insufficient(address, uint256, uint256)"
    guard = "require (n ≤ s.balances msg.sender)"
    source = (ROOT / f"examples/fixed/{name}.lean").read_text()
    if typed:
        source = source.replace("  event Transfer", f"  error {error}\n  event Transfer")
        guard += " else Insufficient(msg.sender, s.balances msg.sender, n)"
    source = source.replace(" : bool =>\n", f" : bool => do\n    {guard}\n", 1)
    assert source.count(guard) == 1
    return source


def guarded_book(folder):
    src = folder / "Token.lean"
    src.write_text(guarded_token("Token", typed=True))
    result = folder / "scoped"
    fixed_certify.certify(src, result, None, trust="native", optimize=True,
                          pair_scope=ROOT / "examples/fixed/Token.scope.json")
    package = result / "package"
    assert "verify_no_peers" in (result / "PairScope.lean").read_text()
    extra = json.loads((package / "trust.json").read_bytes())["additional"]
    assert any("selector" in f["claim"] and f["provider"] == "native_decide" for f in extra)
    assert any("Eventful.tag" in f["claim"] and f["provider"] == "native_decide" for f in extra)
    methods = {"totalSupply()", "balanceOf(address)", "transfer(address,uint256)",
               "approve(address,uint256)", "allowance(address,address)", "transferFrom(address,address,uint256)"}
    report = priced("verify", src, package, methods, "native")
    assert [e["signature"] for e in report["errors"]] == ["Insufficient(address,uint256,uint256)"]
    with chain.anvil() as rpc:
        exercise(rpc, package, typed=True)


def main():
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    for typed in (True, False):
        source = guarded_token("Points", typed=typed)
        with TemporaryDirectory() as folder:
            src = Path(folder) / "Points.lean"
            src.write_text(source)
            package = src.with_suffix("")
            methods = {"totalSupply()", "balanceOf(address)", "transfer(address,uint256)"}
            report = priced("build", src, package, methods, "native")
            assert bool(report["errors"]) == typed
            assert priced("verify", src, package, methods, "native") == report
            assert not (package / "assumptions.json").exists()
            assert "Timed.Total " in (package / "Expected.lean").read_text()
            with chain.anvil() as rpc:
                exercise(rpc, package, typed=typed)
            if typed:
                reject_wrong_balance(src, package)
    with TemporaryDirectory() as tmp:
        guarded_book(Path(tmp))


if __name__ == "__main__":
    main()
