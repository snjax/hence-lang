"""Mixed shared-kernel exit selection and archive replay. Add --anvil for Schedule."""
import argparse
from hashlib import sha256
from pathlib import Path
from unittest.mock import patch

from test_shared_layout import ORDER, check, compile_mixed, link, three_math
from backend import constructor, fixed_dispatch, lift


def legacy(compile_image, **options):
    with patch.object(link, "_layouts", return_value=[("legacy", {})]):
        return compile_image(**options)


def run():
    # Golden digests from before the shared fallthrough exit. Include a
    # profiled router, since verification receives no original forecast.
    for options, digest, returns in [
        ({}, "edafdfb897b75fe29125099cf99575a277f08a0fdcbe73799487503dcd7976a0", 1),
        (dict(call_weights={"manager": 10000, "factor": 1}),
         "3596a8b9a392b702d029b2f41dc2124eeaf07db904a9da60b9d0a022b99accfa", 2),
    ]:
        old = legacy(compile_mixed, **options)
        assert sha256(old.code).hexdigest() == digest
        new = compile_mixed(**options)
        assert len(new.code) < len(old.code)
        assert fixed_dispatch.deployment(new.code, None) < fixed_dispatch.deployment(old.code, None)
        assert new.code.count(lift.SIZED_RETURN) == returns
        for rt in (old, new):
            check(rt, ORDER)
            assert compile_mixed(match_code=rt.code) == rt
    # Do not pay for private exits when the forecast favors the shared path.
    assert compile_mixed(call_weights={"sample": 10000}).code.count(lift.SIZED_RETURN) == 1
    assert compile_mixed(expected_calls=10000).code.count(lift.SIZED_RETURN) == 2
    split = compile_mixed(call_weights={"factor": 5000})
    check(split, ORDER)
    assert compile_mixed(match_code=split.code) == split
    kernel, _ = link.ramp(split.code)
    trace = lift.trace(split.code, split.body_pc[ORDER.index("factor")], query=True,
                       kernels={kernel.pc: (kernel.name, kernel.arity)})
    assert ".branch " in trace and ".swap 1" in trace and trace.count(".word") == 2
    print("Shared exits, weighted inlining and archived layouts passed")


def exercise(rpc, code, plan, methods):
    from allowance_fixture import encode
    init = constructor.creation(code, **{k: v for k, v in plan.items() if k != "width"})
    owner, other = rpc.call("eth_accounts")[:2]
    tx = {"from": owner, "gas": hex(1_000_000)}
    receipt = rpc.send(dict(tx, data="0x"+init.hex()+encode([100])))
    assert receipt["status"] == "0x1"
    tx["to"] = receipt["contractAddress"]
    assert rpc.call("eth_getCode", tx["to"], "latest") == "0x"+code.hex()
    gas = {"deploy": int(receipt["gasUsed"], 16)}

    def call(name, args=(), expected=None):
        data = f"0x{methods[name][0]:08x}"+encode(args)
        message = dict(tx, data=data)
        returned = rpc.call("eth_call", message, "latest")
        assert returned == "0x"+encode([] if expected is None else [expected])
        result = rpc.send(message)
        assert result["status"] == "0x1"
        gas[name] = int(result["gasUsed"], 16)

    call("current", expected=100)
    call("beginTime", expected=0)
    call("schedule", [200, 4_000_000_000])
    call("endTime", expected=4_000_000_000)
    call("freeze")
    call("transferOwnership", [other])
    return gas


def measure():
    import fixed_shared
    import fixed_views
    from allowance_fixture import chain
    example = Path(__file__).resolve().parents[1] / "examples/fixed/Schedule.lean"
    source = example.read_text().rstrip().removesuffix("}") + """
  view beginTime() : uint256 => do return s.started
  view endTime() : uint256 => do return s.deadline
  external transferOwnership(nextOwner : address) => do
    require (msg.sender = s.owner)
    update s { owner = nextOwner }
}
"""
    fixed_views.build_modules(*fixed_views.shared_modules(source))
    group, plan, _, order, getters, updates, methods = fixed_shared.propose(
        fixed_views._prelude("Schedule", source), "Schedule")

    def compile_image(**options):
        return link.compile_runtime(group, three_math.emit_ramp, creation_plan=plan,
                                    order=order, getters=getters, updates=updates, methods=methods, **options)

    with chain.anvil() as rpc:
        # freeze rewrites started. Keep its SSTORE cost identical across
        # layouts even when only one replay crosses a wall-clock second.
        rpc.call("anvil_setBlockTimestampInterval", 1)
        for weights, saved in ((None, 1), ({"endTime": 10000}, 13)):
            old = legacy(compile_image, call_weights=weights)
            new = compile_image(call_weights=weights)
            assert old.dispatch_tags == new.dispatch_tags and old.encoding == new.encoding
            for rt in (old, new):
                assert compile_image(match_code=rt.code) == rt
            before, after = (exercise(rpc, rt.code, plan, methods) for rt in (old, new))
            delta = {k: before[k] - after[k] for k in before}
            deploy = fixed_dispatch.deployment(old.code, plan) - fixed_dispatch.deployment(new.code, plan)
            assert deploy > 0 and delta == dict(deploy=deploy, current=1, beginTime=12, endTime=saved,
                                                 schedule=105, freeze=105, transferOwnership=105), delta
            print(f"Schedule {weights=} {len(old.code)} -> {len(new.code)} bytes: {before} -> {after}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    run()
    if args.anvil:
        measure()
