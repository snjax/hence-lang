"""Compile a relocated shared query and its users. Recheck their bytes and DSL independently."""
import argparse
from dataclasses import replace
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import constructor, fixed, fixed_kernel, fixed_kernel_image as link, generate, three_math, three_pool

SAMPLE = """
namespace Hence.Sample
open DSL.Fixed DSL.ThreePool IR.Auto EVM
open scoped DSL.Fixed
def expectedStop : Event := ⟨"StopRampA",[(.scalar .uint,false),(.scalar .uint,false)]⟩
def expectedRamp : Event := ⟨"RampA",[(.scalar .uint,false),(.scalar .uint,false),(.scalar .uint,false),(.scalar .uint,false)]⟩
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def cells (a : Pool) :=
  [a.futureTime,a.initialA,a.owner,a.futureA,a.initialTime]

def start : Constructor Pool :=
  creation (msg) (rate: uint256) => do
    return {owner := msg.sender, coins := zeros, token := 0, initialA := rate,
            futureA := rate, fee := 0, adminFee := 0, killDeadline := 0}

def entries : List (Endpoint Pool) := api (s, msg) {
  view coefficient() : uint256 => do return ← s.amp msg.time
  external tune(target: uint256, untilTime: uint256) => do
    require (msg.sender = s.owner)
    require (msg.time ≥ (← DSL.Checked.add s.initialTime 42))
    require (untilTime ≥ (← DSL.Checked.add msg.time 43))
    let x ← s.amp msg.time
    require (0 < target ∧ target < 920)
    if x ≤ target then require (target ≤ (← DSL.Checked.mul x 7))
    else require (x ≤ (← DSL.Checked.mul target 7))
    emit {s with initialA := x, futureA := target,
                 initialTime := msg.time, futureTime := untilTime}
      expectedRamp [x,target,msg.time,untilTime]
  external pauseRate() => do
    require (msg.sender = s.owner)
    let x ← s.amp msg.time
    emit {s with initialA := x, futureA := x, initialTime := msg.time, futureTime := msg.time}
      expectedStop [x,msg.time]
}

def group := infer_kernel entries selecting [0,1,2] using cells with_fn DSL.ThreePool.Math.ramp
"""
IMPORTS = "import Hence.ThreePool.Storage\n"


def candidate(sample):
    source = IMPORTS + fixed_kernel.driver() + sample + f"\n#eval {fixed_kernel.EXPORT} group\n"
    return json.loads(fixed._lake("env", "lean", "--stdin", source=source))


def assemble(plan):
    return link.compile_runtime(plan, three_math.emit_ramp)


def deployment(rt):
    source = IMPORTS + fixed.CONSTRUCTOR.read_text() + SAMPLE + "\n#eval Timed.printPlan start cells\n"
    plan = json.loads(fixed._lake("env", "lean", "--stdin", source=source))
    assert plan.pop("width") == 5
    return "start", plan, constructor.creation(rt.code, **plan)


def certificate(rt, group, deploy=None):
    imports = (*link.IMPORTS, "Hence.ThreePool.Math.Ramp")
    return (IMPORTS + "".join(f"import {module}\n" for module in imports) + SAMPLE
            + link.certificate(rt, group, link.ramp, methods="entries", storage="cells",
                               events="Events.all", rules=("Pool.amp", "emit"), deployment=deploy))


def rejected(source, *parts):
    try:
        fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    except RuntimeError as e:
        if any(part not in str(e) for part in parts) or "timeout" in str(e):
            raise
        return
    raise AssertionError("altered image accepted")


def negative(rt, group):
    # Mutate only the selector in the dispatcher, preserving the body PCs.
    tag = rt.arms[0][0].to_bytes(4, "big")
    assert rt.code.count(tag) == 1
    changed = rt.code.replace(tag, bytes([tag[0] ^ 1]) + tag[1:])
    source = certificate(replace(rt, code=changed), group)
    rejected(source.split("theorem validFn")[0], "GatedBucket")
    # Re-lift the new executable branch. Its byte trace must still be legal,
    # but the DSL rate limit must not move with the executable immediate.
    code = rt.code.replace(generate.push(920), generate.push(921))
    source = certificate(replace(rt, code=code), group)
    rejected(source.split("def path2")[0], "unsolved goals", "< 920", "< 921")


def check_split(group):
    # The sample's deadline is in slot 0. Exercise the short path at an
    # unrelated layout and re-lift a substitution of initial for future.
    rt = link.compile_runtime(group, three_math.emit_ramp, call_weights={"coefficient": 5000})
    source = certificate(rt, group)
    assert "then [0, 3] else [0, 4, 3, 1]" in source
    assert "Ramp.runActive" in source
    fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    read = b"\x50" * 3 + generate.push(3) + b"\x54"
    assert rt.code.count(read) == 1
    code = rt.code.replace(read, b"\x50" * 3 + generate.push(1) + b"\x54")
    bad = certificate(replace(rt, code=code), group).split("def path1")[0]
    assert bad != source.split("def path1")[0]
    rejected(bad, "obligations")
    # The library has no internal expiry check. Inverting the caller's
    # branch must leave an unproved precondition on the live invocation.
    check = bytes.fromhex("804210")
    assert rt.code.count(check) == 2
    code = rt.code.replace(check, bytes.fromhex("804211"), 1)
    bad = certificate(replace(rt, code=code), group).split("def path1")[0]
    rejected(bad, "obligations")


def run(linked):
    fixed._lake("build", "Hence.ThreePool.Storage", "Hence.EVM.Keccak")
    group = candidate(SAMPLE)
    assert group["operands"] == [["slot", i] for i in [1, 3, 4, 0]] + [["time", 0]]
    rt = assemble(group)
    code = rt.code
    assert code.count(generate.push(920)) == 1
    # 43 is also a valid jump target. Match the two arithmetic operands in context.
    assert generate.push(42) + generate.push(4) + b"\x54" in code
    assert generate.push(43) + b"\x42" in code
    assert len(code) <= 461
    assert link.compile_runtime(group, three_math.emit_ramp, match_code=code) == rt
    try:
        link.compile_runtime(group, three_math.emit_ramp, match_code=code + b"\0")
    except ValueError as err:
        assert "unrecognized runtime" in str(err)
    else:
        raise AssertionError("accepted trailing byte")
    if linked:
        fixed._lake("build", *link.IMPORTS, "Hence.ThreePool.Math.Ramp", "Hence.IR.Auto.Batch.Infer")
        fixed._lake("env", "lean", "--trust=0", "--stdin", source=certificate(rt, group, deployment(rt)))
        check_split(group)
        negative(rt, group)
    for variant, reason in [
        (SAMPLE.replace("x ← s.amp msg.time", "x ← s.amp s.futureTime"), "different operands"),
        (SAMPLE.replace("return ← s.amp msg.time", "return (← s.amp msg.time) + 1"),
         "return the shared result unchanged")]:
        try:
            candidate(variant)
        except RuntimeError as err:
            assert reason in str(err), err
        else:
            raise AssertionError("unmatched function accepted")
    try:
        assemble(candidate(SAMPLE.replace("mul target 7", "mul target 8")))
    except ValueError as err:
        assert "different ratios" in str(err)
    else:
        raise AssertionError("asymmetric guards folded together")
    rt, labels, _ = three_pool.runtime()
    assert three_pool.regions.image(rt, min(labels[k] for k in ("getD", "solveY", "ramp"))) in (
        ROOT / "Hence/ThreePool/Code.lean").read_text()
    print(f"Relocated kernel and three users in {len(code)} bytes. Matched {len(rt)} linked ThreePool bytes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    run(parser.parse_args().linked)
