"""Exercise scalar bool/void writes, then replay an incorrect reply against the same ABI."""
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, execute, hexfile, word
import fixed_views as compiler
from test_fixed_views import priced


def exercise(rpc, folder):
    owner, outsider = rpc.call("eth_accounts")[:2]
    init, runtime = (hexfile(folder / f"{k}.hex").hex() for k in ("creation", "runtime"))
    base = {"from": owner, "gas": hex(500_000)}
    creation = execute(rpc, dict(base, data="0x" + init + word(100)), (True, "0x" + runtime))
    target = creation["contractAddress"]
    names = ("available", "reserved", "paid")
    views = [rpc.keccak(f"{name}()".encode())[:10] for name in names]

    def call(name, n, after, *, sender=owner, ok=True):
        tag = rpc.keccak(f"{name}(uint256)".encode())[:10]
        tx = dict(base, to=target, data=tag + word(n))
        tx["from"] = sender
        reply = "0x" + word(1) if ok and name != "cancel" else "0x"
        assert rpc.query(tx) == (ok, reply)
        receipt = rpc.send(tx)
        logs = []
        if ok and name == "reserve":
            topics = [rpc.keccak(b"Reserved(address,uint256)"), "0x" + word(owner)]
            logs = [dict(address=target, topics=topics, data="0x" + word(n))]
        assert (receipt["status"], chain.logs(receipt)) == (hex(int(ok)), logs)
        for selector, expected in zip(views, after, strict=True):
            assert rpc.query(dict(base, to=target, data=selector)) == (True, "0x" + word(expected))

    call("reserve", 1, (100, 0, 0), sender=outsider, ok=False)
    call("reserve", 101, (100, 0, 0), ok=False)
    call("reserve", 80, (20, 80, 0))
    call("cancel", 17, (37, 63, 0))
    call("settle", 64, (37, 63, 0), ok=False)
    call("settle", 63, (37, 0, 63))


def reject_void(src, folder):
    source = compiler.prelude(src)
    plan = compiler.propose(source, src.stem)
    rows = plan[2].rows
    # Keep the mixed header checker active while generating STOP for reserve.
    assert rows["settle"]["ack"] and rows["reserve"]["ack"]
    del rows["reserve"]["ack"]
    wrong = compiler.generate_package("build", src, None, "native", src.read_text(),
                                      proposal=compiler.Proposal(src.stem, source, plan))
    assert wrong["runtime.hex"] != (folder / "runtime.hex").read_text()
    assert wrong["abi.json"] == (folder / "abi.json").read_text()
    try:
        compiler.replay(wrong, "native")
    except SystemExit as exc:
        errors = re.findall(r"(\w+\.lean):(\d+):\d+: error:", str(exc))
        lines = wrong["Certificate.lean"].splitlines()
        if "verifyHeaders" not in str(exc) or not errors or any(
                module != "Certificate.lean" or "verify_guard_paths" not in lines[int(n) - 1]
                for module, n in errors):
            raise
    else:
        raise AssertionError("accepted a void return for a bool method")


def check(tmp):
    src = ROOT / "examples/fixed/Budget.lean"
    target = tmp / "package"
    names = {"available()", "reserved()", "paid()", "reserve(uint256)", "cancel(uint256)", "settle(uint256)"}
    costs = priced("build", src, target, names, "native")
    assert priced("verify", src, target, names, "native") == costs
    with chain.anvil() as rpc:
        exercise(rpc, target)
    reject_void(src, target)
    # The same header proof must compose with actual child calls and views
    # even for a single scalar assignment without a log.
    mixed = tmp / "Collection.lean"
    original = (src.parent / mixed.name).read_text().rstrip()
    assert original.endswith("}")
    mixed.write_text(original[:-1] + """
  external reset(n : uint256) : bool => do
    require (msg.sender = s.token)
    update s { last = n }
}
""")
    methods = {"stored()", "balance()", "collect(uint256)", "reset(uint256)"}
    priced("build", mixed, tmp / "mixed", methods, "native")
    print("Scalar acknowledgements verified in local and mixed APIs, missing return rejected.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions are required")
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
