"""Replay packed Fixed ramp callers and the older, independently linked layout."""
import argparse
from hashlib import sha256
from unittest.mock import patch

from test_shared_layout import GROUP, lift, link, three_math
from backend import constructor, fixed_dispatch


A, B, RESULT = ["arg", 0], ["arg", 1], ["temp", 0]
TAG = (1 << 255) + 13
CHANGE = dict(name="setRange", selector=0x75330005, types=["uint256"] * 2,
              tests=[["lt", ["lit", 0], B], ["lt", B, A]],
              writes=[[1, RESULT], [3, B], [4, A]],
              logs=[dict(tag=TAG, args=[[False, x] for x in (RESULT, B, A, B)])])
PLAN = dict(types=[], bindings=[(3, "lit", 77)])


def linked(row, **opts):
    group = dict(GROUP, uses=[(row, None), *GROUP["uses"]])
    return link.compile_runtime(group, three_math.emit_ramp, creation_plan=PLAN, **opts)


def hints(rt):
    kernel, _ = link.ramp(rt.code)
    calls = {kernel.pc: (kernel.name, kernel.arity)}
    return [lift.trace(rt.code, start, effects=True, arithmetic=True, kernels=calls)
            for start in rt.body_pc[1:]]


def run():
    opts = dict(call_weights={"factor": 1200})
    with patch.object(link, "_layouts", return_value=[("ramp-fallthrough", {})]):
        old = linked(CHANGE, **opts)
    assert sha256(old.code).hexdigest() == "1e99795f7c6fa74679a4a17ac1fc8a96143a068f7c0a06a2d6c16e924818cc29"
    new = linked(CHANGE, **opts)
    # The final use falls through. Two distinct event fields survive
    # across the first invocation, including a repeated field reloaded once.
    former, jump = hints(old)
    packed, straight = hints(new)
    assert ".go " in jump and ".go " not in straight and ".invoke sharedFn" in straight
    assert former.count(".input") == 6 and packed.count(".input") == 3
    assert ".invoke sharedFn" in packed and packed.count(".mstore") == 4
    assert len(new.code) < len(old.code)
    assert fixed_dispatch.deployment(new.code, PLAN) < fixed_dispatch.deployment(old.code, PLAN)
    for rt in (old, new):
        assert linked(CHANGE, match_code=rt.code) == rt
    # Tests needing the result run after the kernel. A snapshot of
    # overwritten storage also prevents streaming event arguments.
    late = dict(CHANGE, tests=[["lt", RESULT, B]])
    snapshot = dict(CHANGE, logs=[dict(tag=TAG, args=[[False, x] for x in (RESULT, B, A, ["slot", 3])])])
    for row in (late, snapshot):
        rt = linked(row, **opts)
        assert linked(row, match_code=rt.code) == rt
        assert ".input" in hints(rt)[0].split(".invoke sharedFn")[1]
    print(f"Shared action layout and archive replay passed ({len(old.code)} -> {len(new.code)} bytes)")
    return old, new


def exercise(rpc, rt):
    from allowance_fixture import encode, word
    owner = rpc.call("eth_accounts")[0]
    tx = {"from": owner, "gas": hex(1_000_000)}
    receipt = rpc.send(dict(tx, data="0x" + constructor.creation(rt.code, **PLAN).hex()))
    assert receipt["status"] == "0x1"
    tx["to"] = receipt["contractAddress"]
    assert rpc.call("eth_getCode", tx["to"], "latest") == "0x" + rt.code.hex()
    gas = [int(receipt["gasUsed"], 16)]
    state = [0, 0, 0, 77, 0]
    for a, b in ((9, 0), (9, 9), (9, 4), (1, 7), (15, 7)):
        receipt = rpc.send(dict(tx, data=f"0x{CHANGE['selector']:08x}" + encode([a, b])))
        if 0 < b < a:
            assert receipt["status"] == "0x1"
            log, = receipt["logs"]
            assert log["topics"] == ["0x" + word(TAG)]
            assert log["data"] == "0x" + encode([state[3], b, a, b])
            state[1], state[3], state[4] = state[3], b, a
            gas.append(int(receipt["gasUsed"], 16))
        else:
            assert receipt["status"] == "0x0" and not receipt["logs"]
        rpc.check([("eth_getStorageAt", [tx["to"], hex(i), "latest"], "0x" + word(x))
                   for i, x in enumerate(state)], "streamed arguments")
    receipt = rpc.send(dict(tx, data=f"0x{GROUP['uses'][0][0]['selector']:08x}"))
    assert receipt["status"] == "0x1"
    assert rpc.call("eth_getStorageAt", tx["to"], "0x1", "latest") == "0x" + word(state[3])
    gas.append(int(receipt["gasUsed"], 16))
    return gas


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    images = run()
    if args.anvil:
        from allowance_fixture import chain
        with chain.anvil() as rpc:
            old, new = (exercise(rpc, x) for x in images)
            assert all(a > b for a, b in zip(old, new, strict=True)), (old, new)
            print(f"Anvil deployment and successful writes {old} -> {new}")
