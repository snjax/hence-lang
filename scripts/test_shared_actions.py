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


def input_checks():
    # A cold storage condition, a checked bound and two guard operands
    # that the packed layout reuses for writes and logging.
    read = ["lt", ["lit", 0], ["slot", 3]]
    row = dict(CHANGE, before=[read, ["add", B, ["lit", 1]], ["le", RESULT, A]])
    for layout, opts in (("legacy", {}), ("ramp-packed-fallthrough", dict(call_weights={"factor": 1200}))):
        with patch.object(link, "_layouts", return_value=[("local-" + layout, {})]):
            old = linked(row, **opts)
        new = linked(row, **opts)
        if opts:
            # Compare just the order of checks on the same kernel.
            assert link.ramp(new.code)[0].accepts
            with patch.object(link, "_layouts", return_value=[("local-" + layout + "-inputs", {})]):
                new = linked(row, **opts)
        assert len(old.code) == len(new.code)
        assert linked(row, match_code=old.code) == old
        assert linked(row, match_code=new.code) == new
        prev, now = (hints(rt)[0].split(".invoke sharedFn")[0] for rt in (old, new))
        assert prev.index(".load") < prev.index(".calc .add")
        assert now.index(".calc .add") < now.rindex(".input") < now.index(".load")
        # Leave dependent comparisons and other slot reads in order.
        for other in (dict(row, tests=[["lt", RESULT, B]]),
                      dict(row, tests=[["lt", B, ["slot", 2]]])):
            assert hints(linked(other, **opts))[0].split(".calc .add")[0].count(".load") == 1
        yield old, new


def range_checks():
    # The bounded argument is the second word. The same word is reused by
    # an arithmetic guard, two log fields and a storage assignment.
    opts = dict(call_weights={"factor": 1200})
    read = ["lt", ["lit", 0], ["slot", 3]]
    before = [read, ["add", B, ["lit", 1]], ["le", RESULT, A]]
    row = dict(CHANGE, before=before, tests=[["lt", ["lit", 0], B], ["lt", B, ["lit", 8]]])
    with patch.object(link, "_layouts", return_value=[("local-ramp-packed-fallthrough-inputs", {})]):
        old = linked(row, **opts)
    new = linked(row, **opts)
    assert len(new.code) < len(old.code)
    for rt in (old, new):
        assert linked(row, match_code=rt.code) == rt
    trace = hints(new)[0]
    assert trace.index(".binary .sub") < trace.index(".binary .gt") < trace.index(".calc .add")
    assert ".binary .sub" not in hints(old)[0]
    # Do not combine guards for different operands, weak bounds or an empty range.
    for lower, upper in ((A, 8), (B, 1)):
        other = dict(row, tests=[["lt", ["lit", 0], lower], ["lt", B, ["lit", upper]]])
        assert ".binary .sub" not in hints(linked(other, **opts))[0]
    weak = dict(row, tests=[row["tests"][0], ["le", B, ["lit", 8]]])
    assert ".binary .sub" not in hints(linked(weak, **opts))[0]
    return old, new


def run():
    # A probe is local all the way to the terminal opcode. A real acquire
    # must release the slot on success, even for an empty body.
    for code in (lift.ACQUIRE + lift.STOP, lift.LOCAL + lift.RELEASE,
                 lift.LOCAL + b"\xf1" + lift.STOP, lift.LOCAL + b"\xfa" + lift.STOP):
        try:
            lift.trace(code, 0, effects=True)
        except ValueError as err:
            assert "unsupported opcode" in str(err), err
        else:
            raise AssertionError(f"lift accepted invalid action {code.hex()}")
    opts = dict(call_weights={"factor": 1200})
    with patch.object(link, "_layouts", return_value=[("ramp-fallthrough", {})]):
        old = linked(CHANGE, **opts)
    assert sha256(old.code).hexdigest() == "1e99795f7c6fa74679a4a17ac1fc8a96143a068f7c0a06a2d6c16e924818cc29"
    with patch.object(link, "_layouts", return_value=[("ramp-packed-fallthrough", {})]):
        locked = linked(CHANGE, **opts)
    assert sha256(locked.code).hexdigest() == "1d44493d762d3bf79e4e601aabd576a6305fd853e4bc2e3e8d4f8dc45b397994"
    with patch.object(link, "_layouts", return_value=[("local-ramp-packed-fallthrough", {})]):
        new = linked(CHANGE, **opts)
    active = linked(CHANGE, **opts)
    assert link.ramp(active.code)[0].accepts and not link.ramp(new.code)[0].accepts
    assert len(active.code) < len(new.code)
    assert len(new.code) + 8 == len(locked.code)
    assert all(new.code.startswith(lift.LOCAL, pc) for pc in new.body_pc[1:])
    assert all(locked.code.startswith(lift.ACQUIRE, pc) for pc in locked.body_pc[1:])
    # The final use falls through. Two distinct event fields survive
    # across the first invocation, including a repeated field reloaded once.
    former, jump = hints(old)
    packed, straight = hints(new)
    assert ".go " in jump and ".go " not in straight and ".invoke sharedFn" in straight
    assert former.count(".input") == 6 and packed.count(".input") == 3
    assert ".invoke sharedFn" in packed and packed.count(".mstore") == 4
    assert len(new.code) < len(old.code)
    assert fixed_dispatch.deployment(new.code, PLAN) < fixed_dispatch.deployment(old.code, PLAN)
    for rt in (old, locked, new, active):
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
    return old, locked, new, active


def check_gate(rpc, tx):
    from allowance_fixture import encode
    # A delegatecall sees its caller's live lock. A staticcall to the
    # deployed contract sees a free slot and must fault on the probe even
    # if the following business checks would reject this specific input.
    helper = rpc.call("eth_accounts")[1]
    for args in (None, (9, 4), (9, 0)):
        call = GROUP if args is None else CHANGE
        data = f"0x{call['selector']:08x}" + encode(args or [])
        for busy in (True, False):
            setup, opcode = ("60255f5d", "f4") if busy else ("", "fa")
            # Copy calldata, set a foreign lock if requested, and return
            # [child success, own transient slot 0] to the trace checker.
            code = "0x365f5f37" + setup + "5f5f365f73" + tx["to"][2:] + "5a" + opcode + "5f525f5c60205260405ff3"
            frame = rpc.call("debug_traceCall", dict(tx, to=helper, data=data), "latest",
                             {"tracer": "callTracer", "stateOverrides": {helper: {"code": code}}})
            child, = frame["calls"]
            assert child["to"] == tx["to"] and child["input"] == data and not child.get("calls")
            view = args is None
            assert frame["output"] == "0x" + encode([int(view and not busy), 37 if busy else 0])
            if busy:
                assert child["type"] == "DELEGATECALL" and child["error"] == "execution reverted"
            else:
                assert child["type"] == "STATICCALL"
                assert child.get("error") == (None if view else "StateChangeDuringStaticCall")
            assert child.get("output", "0x") == "0x" + encode([77] if view and not busy else [])


def exercise(rpc, rt, *, upper=None):
    from allowance_fixture import encode, word
    owner = rpc.call("eth_accounts")[0]
    tx = {"from": owner, "gas": hex(1_000_000)}
    receipt = rpc.send(dict(tx, data="0x" + constructor.creation(rt.code, **PLAN).hex()))
    assert receipt["status"] == "0x1"
    tx["to"] = receipt["contractAddress"]
    assert rpc.call("eth_getCode", tx["to"], "latest") == "0x" + rt.code.hex()
    check_gate(rpc, tx)
    gas, denied = [int(receipt["gasUsed"], 16)], []
    state = [0, 0, 0, 77, 0]
    cases = [(9, 0), (9, 9), (9, 4), (1, 7), (15, 7)]
    if upper is not None:
        cases.extend([(15, 1), (15, upper), ((1 << 256)-1, (1 << 256)-2)])
    for a, b in cases:
        receipt = rpc.send(dict(tx, data=f"0x{CHANGE['selector']:08x}" + encode([a, b])))
        if 0 < b < a and (upper is None or b < upper):
            assert receipt["status"] == "0x1"
            log, = receipt["logs"]
            assert log["topics"] == ["0x" + word(TAG)]
            assert log["data"] == "0x" + encode([state[3], b, a, b])
            state[1], state[3], state[4] = state[3], b, a
            gas.append(int(receipt["gasUsed"], 16))
        else:
            assert receipt["status"] == "0x0" and not receipt["logs"]
            denied.append(int(receipt["gasUsed"], 16))
        rpc.check([("eth_getStorageAt", [tx["to"], hex(i), "latest"], "0x" + word(x))
                   for i, x in enumerate(state)], "streamed arguments")
    receipt = rpc.send(dict(tx, data=f"0x{GROUP['uses'][0][0]['selector']:08x}"))
    assert receipt["status"] == "0x1"
    assert rpc.call("eth_getStorageAt", tx["to"], "0x1", "latest") == "0x" + word(state[3])
    gas.append(int(receipt["gasUsed"], 16))
    return gas, denied


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    images = run()
    guarded = list(input_checks())
    ranges = range_checks()
    if args.anvil:
        from allowance_fixture import chain
        with chain.anvil() as rpc:
            (old, failures), (new, denied) = (exercise(rpc, x, upper=8) for x in ranges)
            assert sum(new) < sum(old) and sum(denied) <= sum(failures)
            print(f"Anvil merged range: rejects {failures} -> {denied}, deployment and writes {old} -> {new}")
            for pair in guarded:
                (before, rejected), (after, denied) = (exercise(rpc, x) for x in pair)
                assert before == after and len(rejected) == 3
                # A cold SLOAD disappears on each rejected input. Anvil
                # may still charge the transaction calldata floor.
                assert all(a - b >= 1900 for a, b in zip(rejected, denied, strict=True))
                print(f"Anvil input checks: rejects {rejected} -> {denied}, success unchanged")
            (old, _), (locked, failures), (new, denied), (active, refused) = (exercise(rpc, x) for x in images)
            assert denied == refused and all(a > b for a, b in zip(new, active, strict=True))
            print(f"Anvil expired actions {new} -> {active}, rejects unchanged")
            # The transaction calldata floor can hide the one-gas
            # difference when a guard rejects before the first SLOAD.
            assert len(denied) == 3 and all(a - b in (0, 1) for a, b in zip(failures, denied, strict=True))
            assert locked[0] > new[0] and all(a - b == 105 for a, b in zip(locked[1:], new[1:], strict=True))
            print(f"Anvil locked and static calls passed. Packed layout {locked} -> {new}")
            assert all(a > b for a, b in zip(old, new, strict=True)), (old, new)
            print(f"Anvil deployment and successful writes {old} -> {new}")
