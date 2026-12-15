"""Compile a relocated shared query and its users. Recheck their bytes and DSL independently."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import checked, fixed, fixed_kernel, generate, lift, lift_kernel, three_math, three_pool

SAMPLE = """
namespace FormalEVM.Sample
open DSL.Fixed DSL.ThreePool IR.Auto EVM
open scoped DSL.Fixed
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def cells (a : Pool) :=
  [a.futureTime,a.initialA,a.owner,a.futureA,a.initialTime]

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
      Events.ramp [x,target,msg.time,untilTime]
  external pauseRate() => do
    require (msg.sender = s.owner)
    let x ← s.amp msg.time
    emit {s with initialA := x, futureA := x, initialTime := msg.time, futureTime := msg.time}
      Events.stop [x,msg.time]
}

def group := infer_kernel entries selecting [0,1,2] using cells with_fn DSL.ThreePool.Math.ramp
"""
IMPORTS = "import FormalEVM.ThreePool.Storage\n"


def candidate(sample):
    source = IMPORTS + fixed_kernel.driver() + sample + f"\n#eval {fixed_kernel.EXPORT} group\n"
    return json.loads(fixed._lake("env", "lean", "--stdin", source=source))


def assemble(plan):
    generate.OPS.setdefault("LOG1", 0xa1)
    image = generate.Image()
    image.emit("STOP reject: DEST 0 0 REVERT reply: DEST 0 STORE 32 0 RETURN done: DEST 0 0 TSTORE STOP")

    def arm(name):
        image.emit(name + (":" if name == plan["name"] else ": 1 0 TSTORE"))

    fixed_kernel.emit_group(plan, arm, lambda t: image.emit(checked.checked(t, "reject")),
                            target="curve", entry="value", sites=("one", "two"), join="limit",
                            reject="@reject JUMPI", done="@done JUMP", reply="reply")
    three_math.emit_ramp(image, label="curve")
    return image.link(), image.labels


def certificate(code, labels):
    pc, live, up, bad = lift_kernel.amplification(code)
    k = lift_kernel.Kernel("function", pc, bad, 5, 25, "DSL.ThreePool.Math.ramp",
                           "ThreePool.Math.runRamp", "cert")
    src = ("import FormalEVM.ThreePool.KernelBindings\nimport FormalEVM.ThreePool.Math.Ramp\n"
           "import FormalEVM.IR.Auto.Calculations\n") + SAMPLE + f"""
open IR.Auto.FrameProof
def code : Bytes := {list(code)}
theorem cert : ThreePool.Math.checkRamp code {pc} {live} {up} {bad} = true := by decide +kernel
{k.declaration()}
"""
    for i, name in enumerate(("coefficient", "tune", "pauseRate")):
        start = labels[name]
        trace = lift.trace(code, start, query=i == 0, effects=i != 0, arithmetic=i != 0,
                           kernels={pc: ("function", 5)})
        pre = "ThreePool.ampWords"
        if i == 0:
            kind = "Query.Trace"
            path = f"tr{i}.check code (jumpdests code) {start}"
            claim = f"Query.Implements (Eventful.Ready {pre} cells) [0,4,3,1]"
            tactic = "replay_queries [cells,ThreePool.ampWords,Pool.amp,function]"
        else:
            kind = "FrameProof.Flow"
            path = f"guards code {start} && tr{i}.check code (jumpdests code) true false {start+4}"
            claim = f"Eventful.Implements Events.all {pre} cells"
            tactic = ("replay_calculations [cells,ThreePool.ampWords,Pool.amp,function,Kernel.eval,emit]"
                      if i == 1 else
                      "replay_events [cells,ThreePool.ampWords,Pool.amp,function,Kernel.eval,modulus,emit]")
        src += f"""
def tr{i} : {kind} := {trace}
example : ({path}) = true := by decide +kernel
example : obligations ({claim}) (pick entries [{i}]) [tr{i}] := by
  unfold tr{i}
  {tactic}
"""
    return src


def run(linked):
    group = candidate(SAMPLE)
    assert group["operands"] == [["slot", i] for i in [1, 3, 4, 0]] + [["time", 0]]
    code, labels = assemble(group)
    assert code.count(generate.push(920)) == 1
    assert code.count(generate.push(42)) == code.count(generate.push(43)) == 1
    assert len(code) < 480
    if linked:
        fixed._lake("build", "FormalEVM.ThreePool.KernelBindings", "FormalEVM.ThreePool.Math.Ramp",
                    "FormalEVM.IR.Auto.Calculations")
        fixed._lake("env", "lean", "--trust=0", "--stdin", source=certificate(code, labels))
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
        ROOT / "FormalEVM/ThreePool/Code.lean").read_text()
    print(f"Relocated kernel and three users in {len(code)} bytes. Matched {len(rt)} linked ThreePool bytes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    run(parser.parse_args().linked)
