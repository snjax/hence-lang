"""Exercise mixed shared-function layouts using only linked EVM bytes and plan hints."""
from pathlib import Path
from unittest.mock import patch
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from backend import fixed, fixed_kernel_image as link, fixed_updates, lift, three_math


def write(name, selector, types, slot, value, **extra):
    return dict(name=name, selector=selector, types=types, tests=[], writes=[[slot, value]], logs=[], **extra)


FREEZE = write("freeze", 0x22330002, [], 1, ["temp", 0])
GROUP = dict(name="factor", selector=0x11330001,
             operands=[["slot", i] for i in (1, 3, 4, 0)] + [["time", 0]], uses=[(FREEZE, None)])
GETTERS = fixed.Getters.parse([["sample", 5, "uint256", 3], ["manager", 2, "address", None]])
UPDATES = fixed_updates.Updates([
    write("assign", 0x55330005, ["address"], 2, ["arg", 0], ack=True),
    write("reset", 0x66330006, [], 4, ["time", 0])])
# Catalogue order, body layout, DSL order and weighted router order may all differ.
METHODS, _ = fixed.catalogue(dict(methods=[
    ("assign", 0x55330005, 1, False), ("factor", 0x11330001, 0, True),
    ("freeze", 0x22330002, 0, False), ("manager", 0x44330004, 0, True),
    ("reset", 0x66330006, 0, False), ("sample", 0x33330003, 1, True)], events=[]))
ORDER = ["reset", "freeze", "sample", "factor", "assign", "manager"]


def compile_mixed(**options):
    config = dict(order=ORDER, getters=GETTERS, updates=UPDATES, methods=METHODS)
    return link.compile_runtime(GROUP, three_math.emit_ramp, **(config | options))


def check(rt, order):
    assert rt.bounded
    assert rt.action_indices == tuple(i for i, name in enumerate(order) if name in UPDATES.names)
    assert [(tag, width) for tag, _, _, width in rt.arms] == [
        (METHODS[name][0], 4 + 32 * METHODS[name][1]) for name in order]
    kernel, _ = link.ramp(rt.code)
    kernel_map = {kernel.pc: (kernel.name, kernel.arity)}
    bodies = dict(zip(order, rt.body_pc, strict=True))
    for name in ("factor", "freeze"):
        view = name == "factor"
        hint = lift.trace(rt.code, bodies[name], query=view, effects=not view,
                          arithmetic=not view, kernels=kernel_map)
        assert ".invoke sharedFn" in hint and (".word" if view else ".done") in hint
    for name in GETTERS.names:
        hint = lift.trace(rt.code, bodies[name])
        assert ".load" in hint and ".word" in hint
        assert (".revert" in hint) == (name == "sample")
    for name in UPDATES.names:
        hint = lift.guarded(rt.code, bodies[name], arithmetic=True)
        assert ".store" in hint and ".done" in hint
        assert ("⟨4,160⟩" in hint) == (name == "assign")


def reject(message, **options):
    try:
        compile_mixed(**options)
    except ValueError as e:
        assert message in str(e), str(e)
    else:
        raise AssertionError(f"expected rejection: {message}")


def run():
    legacy = link.compile_runtime(GROUP, three_math.emit_ramp)
    assert legacy.action_indices == (1,)
    named = link.compile_runtime(GROUP, three_math.emit_ramp, order=["factor", "freeze"])
    assert named.code == legacy.code and named.action_indices == ()
    # An updates-only extension needs no separate catalogue. Six plain
    # actions used to share one release across the two emitters.
    more = fixed_updates.Updates([write(f"set{i}", 0x77110010 + i, ["uint256"], i, ["arg", 0])
                                  for i in range(5)])
    many = link.compile_runtime(GROUP, three_math.emit_ramp, updates=more)
    with patch.object(link, "_layouts", return_value=[("legacy", {})]):
        archive = link.compile_runtime(GROUP, three_math.emit_ramp, updates=more)
    assert archive.code.count(lift.RELEASE) == 1
    assert many.action_indices == tuple(range(2, 7))
    for rt, entry in ((archive, lift.ACQUIRE), (many, lift.LOCAL)):
        assert all(rt.code.startswith(entry, pc) for pc in rt.body_pc[1:])
        assert link.compile_runtime(GROUP, three_math.emit_ramp, updates=more, match_code=rt.code) == rt
    assert all(".done" in lift.guarded(many.code, many.body_pc[i]) for i in many.action_indices)
    kernel, _ = link.ramp(many.code)
    assert ".done" in lift.trace(many.code, many.body_pc[1], effects=True,
                                  kernels={kernel.pc: (kernel.name, kernel.arity)})

    check(compile_mixed(order=None), ["factor", "freeze", *GETTERS.names, *UPDATES.names])
    check(compile_mixed(order=ORDER[::-1]), ORDER[::-1])
    rt = compile_mixed(call_weights={"manager": 10000, "factor": 1})
    check(rt, ORDER)
    assert rt.route_arms != rt.arms
    assert compile_mixed(match_code=rt.code) == rt
    reject("unrecognized runtime", match_code=rt.code + b"\x00")
    reject("unknown Fixed method", call_weights={"unknown": 1})
    for order in (ORDER[:-1], ORDER + ["assign"], ORDER[:-1] + ["sample"], ORDER[:-1] + ["unknown"]):
        reject("each endpoint exactly once", order=order)
    reject("getter selector", methods=None)
    for change in ({"extra": (1, 0, True)}, {"factor": (2, 0, True)}, {"assign": (0x55330005, 1, True)},
                   {"sample": (0x33330003, 0, True)}):
        reject("disagree", methods=METHODS | change)
    reject("duplicate selector", methods=METHODS | {"sample": (0x22330002, 1, True)})
    reject("ambiguous method", getters=fixed.Getters.parse([["factor", 1, "uint256", None]]))
    reject("ambiguous method", updates=fixed_updates.Updates([FREEZE]))
    print("Mixed shared kernel, getters and updates: layout and rejection checks passed")


if __name__ == "__main__":
    run()
