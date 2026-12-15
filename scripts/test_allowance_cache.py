"""Run a built Fixed AllowanceCache with an ERC-20 and a callback peer on Cancun.

    python3 scripts/test_allowance_cache.py .work/AllowanceCache
"""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "bench"), str(ROOT)]
from run import MAX, chain, execute, hexfile
from scenario import signature, word
from static_forward import create
from test_oracle_cache import callback
from backend.generate import Image


def relay(cache, token):
    """Give a contract caller its own approval, distinct from its tx.origin."""
    image = Image()
    image.emit(f"""
        0 LOAD 0 STORE 32 LOAD 32 STORE 64 LOAD 64 STORE
        32 0 SIZE 0 0 SIZE 4 EQ @client JUMPI
        {token} @send JUMP
        client: DEST {cache}
        send: DEST GAS CALL ISZERO @fail JUMPI RETURNDATASIZE 0 RETURN
        fail: DEST 0 0 REVERT
    """)
    return image.link()


def exercise(rpc, package):
    assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
    abi = json.loads((package / "abi.json").read_bytes())
    assert len(abi) == 4
    assert {signature(e) if e["type"] == "function" else e["type"]:
            (e["stateMutability"], [arg["type"] for arg in e["inputs"]],
             [out["type"] for out in e.get("outputs", [])]) for e in abi} == {
        "constructor": ("nonpayable", ["address"], []),
        "stored()": ("view", [], ["uint256"]),
        "live()": ("view", [], ["uint256"]),
        "sync()": ("nonpayable", [], []),
    }
    tags = {sig.split("(")[0]: rpc.keccak(sig.encode())[:10] for sig in (
        "live()", "stored()", "sync()", "approve(address,uint256)", "allowance(address,address)")}
    init, rt = (hexfile(package / f"{k}.hex") for k in ("creation", "runtime"))
    deployer, alice, bob = rpc.call("eth_accounts")[:3]
    base = {"from": deployer, "gas": hex(1_000_000)}

    def check(peer, cache, saved):
        rpc.check([
            ("eth_getStorageAt", [cache, "0x0", "latest"], "0x"+word(peer)),
            ("eth_getStorageAt", [cache, "0x1", "latest"], "0x"+word(saved)),
            *(("eth_call", [{"from": a, "to": cache, "data": tags["stored"]}, "latest"],
               "0x"+word(saved)) for a in (alice, bob)),
        ], "AllowanceCache")

    def install(peer):
        cache = create(rpc, deployer, rt, init+bytes.fromhex(word(peer)))
        check(peer, cache, 0)
        return cache

    def request(owner, spender):
        return tags["allowance"]+word(owner)+word(spender)

    def invoke(peer, cache, caller, name, reply, *, via=None, tail="", reverted=False):
        data = tags[name]+tail
        tx = {**base, "from": caller, "to": via or cache, "data": data}
        ok = not reverted and len(reply) == 66
        expected = reply if ok and name == "live" else "0x"
        assert rpc.query(tx) == (ok, expected), tx
        receipt = rpc.send(tx)
        assert (receipt["status"], receipt["logs"]) == (hex(int(ok)), []), receipt
        frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        if via:
            frame, = frame["calls"]
        assert (frame["type"], frame["from"], frame["to"], frame["input"]) == (
            "CALL", via or caller, cache, data), frame
        assert frame.get("output", "0x") == expected
        assert frame.get("error") == (None if ok else "execution reverted"), frame
        child, = frame["calls"]
        assert (child["type"], child["from"], child["to"], child["input"]) == (
            "STATICCALL", cache, peer, request(via or caller, cache)), child
        assert child.get("output", "0x") == reply, child
        assert child.get("error") == ("execution reverted" if reverted else None), child
        return child.get("calls", [])

    # Use the repository's ERC-20 with its real mint constructor and approvals.
    receipt = rpc.send(dict(base, data="0x"+hexfile(ROOT / "backend/token.creation.hex").hex()))
    token = receipt["contractAddress"]
    assert receipt["status"] == "0x1"
    assert rpc.call("eth_getCode", token, "latest") == "0x"+hexfile(ROOT / "backend/token.runtime.hex").hex()
    arg = word(token)
    for payload, value in ((word((1 << 160)+int(token, 16)), 0), (arg[:-2], 0), (arg+"00", 0), (arg, 1)):
        execute(rpc, dict(base, data="0x"+init.hex()+payload, value=hex(value)), (False, "0x"))
    cache = install(token)
    router = create(rpc, deployer, relay(cache, token))

    def allowance(owner, spender, amount):
        assert rpc.query(dict(base, to=token, data=request(owner, spender))) == (True, "0x"+word(amount))

    def approve(owner, spender, amount):
        data = tags["approve"]+word(spender)+word(amount)
        tx = {**base, "from": alice if owner == router else owner,
              "to": router if owner == router else token, "data": data}
        assert rpc.query(tx) == (True, "0x"+word(1))
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1"
        allowance(owner, spender, amount)

    approve(alice, bob, 11)
    approve(bob, alice, 12)
    for owner, amount in ((alice, 17), (bob, MAX), (router, 301)):
        approve(owner, cache, amount)
        # The cache never approves anyone, so the reverse pair is always zero.
        allowance(cache, owner, 0)
    prior = 0
    for actor, amount in ((alice, 17), (bob, MAX), (router, 301), (alice, 17), (alice, 0), (bob, MAX)):
        if not amount:
            approve(alice, cache, 0)
        for name in ("live", "sync"):
            # The trailing bytes try to supply different arguments to a zero-argument method.
            forwarded = actor == router
            tail = word(MAX)+word(alice) if actor == bob else ""
            assert not invoke(token, cache, alice if forwarded else actor, name, "0x"+word(amount),
                              via=router if forwarded else None, tail=tail)
            if name == "sync":
                prior = amount
            check(token, cache, prior)
            allowance(actor, cache, amount)
    allowance(alice, bob, 11)
    allowance(bob, alice, 12)
    for name in ("stored", "live", "sync"):
        for data, value in ((tags[name][:-2], 0), (tags[name], 1)):
            execute(rpc, dict(base, to=cache, data=data, value=hex(value)), (False, "0x"))
    execute(rpc, dict(base, to=cache, data="0xffffffff"), (False, "0x"))
    check(token, cache, prior)

    # Exercise the exact return width and observe the nested read under the sync guard.
    peer = create(rpc, deployer, callback(tags["stored"]))
    cache = install(peer)
    prior = 0
    for size in (32, 0, 31, 33, 64, 255, 32):
        execute(rpc, dict(base, to=peer, data="0x"+word(size)), (True, "0x"))
        for name in ("live", "sync"):
            view = name == "live"
            reply = word(99) if size == 255 else word(size + int(view)).ljust(2*size, "0")[:2*size]
            nested, = invoke(peer, cache, bob, name, "0x"+reply, reverted=size == 255)
            assert (nested["type"], nested["from"], nested["to"], nested["input"]) == (
                "STATICCALL", peer, cache, tags["stored"]), nested
            assert nested.get("error") == (None if view else "execution reverted")
            assert nested.get("output", "0x") == ("0x"+word(prior) if view else "0x")
            if not view and size == 32:
                prior = 32
            check(peer, cache, prior)
    print("AllowanceCache Cancun OK: real ERC-20, 3 callers, 12 allowance calls, 14 callbacks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    with chain.anvil() as rpc:
        exercise(rpc, args.package)
