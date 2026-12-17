"""Replay ordered LOGs with pre-state reads, a shared exit and an allowance key."""
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, create, encode, execute, hexfile, word
import fixed_views as compiler
from test_fixed_views import priced


def reject_topic(src, folder):
    source = compiler.prelude(src)
    plan = compiler.propose(source, src.stem)
    plan[2].rows["reserve"]["logs"][1]["tag"] ^= 1
    wrong = compiler.generate_package("build", src, None, "native", src.read_text(),
                                      proposal=compiler.Proposal(src.stem, source, plan))
    assert wrong["abi.json"] == (folder / "abi.json").read_text()
    for name in ("creation.hex", "runtime.hex"):
        before, after = hexfile(folder / name), bytes.fromhex(wrong[name])
        assert sum(a != b for a, b in zip(before, after, strict=True)) == 1
    try:
        compiler.replay(wrong, "native")
    except SystemExit as exc:
        errors = re.findall(r"(\w+\.lean):(\d+):\d+: error:", str(exc))
        lines = wrong["Certificate.lean"].splitlines()
        if 'replay failed for method "reserve" (row 1)' not in str(exc) or not errors or any(
                module != "Certificate.lean" or "replay_header_updates" not in lines[int(n) - 1]
                for module, n in errors):
            raise
    else:
        raise AssertionError("accepted a different second event")


def exercise(rpc, budget, token):
    a, b, c = rpc.call("eth_accounts")[:3]

    def deploy(folder):
        init = hexfile(folder / "creation.hex") + bytes.fromhex(word(100))
        return create(rpc, a, hexfile(folder / "runtime.hex"), init)

    def tx(target, sender, sig, *args):
        data = rpc.keccak(sig.encode())[:10] + encode(args)
        return {"from": sender, "gas": hex(500_000), "to": target, "data": data}

    def log(target, sig, indexed, *args):
        topics = [rpc.keccak(sig.encode()), *("0x" + word(x) for x in indexed)]
        return dict(address=target, topics=topics, data="0x" + encode(args))

    def send(call, *expected):
        assert rpc.query(call) == (True, "0x" + word(1))
        receipt = rpc.send(call)
        assert (receipt["status"], chain.logs(receipt)) == ("0x1", list(expected)), receipt

    t = deploy(budget)
    execute(rpc, tx(t, a, "reserve(uint256)", 101), (False, "0x"))
    call = tx(t, a, "reserve(uint256)", 80)
    # Exhaust the frame on the final LOG after the writes and first two LOGs.
    trace = rpc.call("debug_traceCall", call, "latest", {"disableStorage": True})["structLogs"]
    assert [x["op"] for x in trace if x["op"].startswith("LOG")] == ["LOG2", "LOG3", "LOG3"]
    last = [x for x in trace if x["op"] == "LOG3"][-1]
    low = int(call["gas"], 16) - int(str(last["gas"]), 0) + int(str(last["gasCost"]), 0) - 1
    short = dict(call, gas=hex(low))
    cut = rpc.call("debug_traceCall", short, "latest", {"disableStorage": True})["structLogs"]
    assert cut[-1]["pc"] == last["pc"] and sum(x["op"] == "SSTORE" for x in cut) == 2
    failed = rpc.send(short)
    assert failed["status"] == "0x0" and not failed["logs"] and int(failed["gasUsed"], 16) == low
    balances = "Balances(uint256,uint256)"
    send(call, log(t, "Reserved(address,uint256)", [a], 80),
         log(t, balances, [100, 0]), log(t, balances, [0, 0]))
    send(tx(t, a, "settle(uint256)", 17), log(t, "Reserved(address,uint256)", [a], 17),
         log(t, balances, [80, 0]), log(t, balances, [0, 20]))
    assert rpc.query(tx(t, a, "paid()")) == (True, "0x" + word(17))

    t = deploy(token)
    send(tx(t, a, "approve(address,uint256)", b, 9),
         log(t, "Approval(address,address,uint256)", [a, b], 9))
    delegated = tx(t, b, "transferFrom(address,address,uint256)", a, c, 7)
    send(delegated, log(t, "Transfer(address,address,uint256)", [a, c], 7),
         log(t, "Spent(address,uint256)", [b], 7))
    execute(rpc, delegated, (False, "0x"))
    assert rpc.query(tx(t, a, "allowance(address,address)", a, b)) == (True, "0x" + word(2))


def check(tmp):
    examples = ROOT / "examples/fixed"
    src = tmp / "Budget.lean"
    # Consecutive LOGs with identical topics and no payload have identical
    # tails. Only the final occurrence may branch into the shared exit.
    src.write_text((examples / src.name).read_text().replace(
        "  constructor(", "  event Balances(indexed uint256, indexed uint256)\n  constructor(").replace(
        "emit Reserved(msg.sender, n)", "emit Reserved(msg.sender, n) emit Balances(s.available, s.reserved)"
        " emit Balances(s.reserved, s.paid)").replace(
        "paid += n }", "paid += n } emit Reserved(msg.sender, n) emit Balances(s.reserved, s.paid)"
        " emit Balances(s.paid, s.available)"))
    budget = tmp / "budget"
    methods = {"available()", "reserved()", "paid()", "reserve(uint256)", "cancel(uint256)", "settle(uint256)"}
    costs = priced("build", src, budget, methods, "native")
    assert priced("verify", src, budget, methods, "native") == costs
    reject_topic(src, budget)

    # Both payloads follow the storage-key preimage in memory.
    src = tmp / "Token.lean"
    src.write_text((examples / src.name).read_text().replace(
        "  constructor(", "  event Spent(indexed address, uint256)\n  constructor(").replace(
        "emit Transfer(owner, dst, n)", "emit Transfer(owner, dst, n)\n    emit Spent(msg.sender, n)"))
    token = tmp / "token"
    compiler.run("build", src, token, "native", optimize=True, expected_calls=100)
    with chain.anvil() as rpc:
        exercise(rpc, budget, token)
    print("Ordered events verified, final LOG failure rolled back, altered second topic rejected.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions are required")
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
