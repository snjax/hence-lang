"""Relink the generated D and y loops inside a complete three-pool image."""
import argparse
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import checked
from backend import generate, lift_kernel, three_math, three_pool


EXAMPLES = checked.ROOT / "examples/checked/solvers"
SCOPE = "FormalEVM.ThreePool.Relinked"


def compile_updates(paths, *, optimize=True):
    """The compiler only proposes schedules. Lean obtains the formulas from the bytes."""
    checked.build()
    updates = []
    for i, path in enumerate(paths):
        raw = path.read_bytes()
        desc = checked.describe(raw, solver=True)
        updates.append(three_math.Update.compile(raw, desc, invariant=i == 0, optimize=optimize))
    return tuple(updates)


def certificate(code, labels, updates):
    # Use a separate namespace. Nothing here imports the default runtime.
    source = three_math.binding(SCOPE, labels, updates=updates, window=True, runtime=code)
    inv, out = lift_kernel.solvers(code, updates=True)
    assert (inv.pc, inv.start, out.pc, inv.reject) == tuple(
        labels[k] for k in ("getD", "getD.init", "solveY", "reject"))
    return "import FormalEVM.ThreePool.Math.Kernel\n" + source + f"""
namespace {SCOPE}
open IR.Auto.FrameProof

{inv.declaration()}

{out.declaration()}

theorem deny : World.Execution.Gate.Deny code {labels["reject"]} := by
  constructor <;> decide +kernel
end {SCOPE}

#print axioms {SCOPE}.compiled
#print axioms {SCOPE}.deny
#print axioms {SCOPE}.invariantD
#print axioms {SCOPE}.solveY
"""


def controls():
    # A valid compiler run for a *different* formula must pass standalone
    # validation, yet fail linkage to the original mathematical recurrence.
    original = (EXAMPLES / "Invariant.fem").read_bytes()
    raw = original.replace(b"u + 3 *", b"u + 2 *")
    altered = three_math.Update.compile(raw, checked.describe(raw, solver=True), invariant=True)
    image = generate.Image()
    image.emit("reject: DEST 0 0 REVERT")
    altered.iteration.emit_loop(image, label="update", reject="reject")
    code = image.link()
    pc = image.labels["update"]
    return f"""
namespace {SCOPE}
open IR.Checked ThreePool.Math
{checked.SETTINGS}
def altered : Loop.Update := {altered.lean()}
def other : EVM.Bytes := {list(code)}
def recurrence := altered.body (Auto.order true)
example : Loop.check other 0 {pc} 5 1 recurrence altered.plan = true := by decide +kernel
example : Auto.test altered other 0 {pc} invOps 7 true = false := by decide +kernel
example : Loop.check (other.set {pc+1} 0) 0 {pc} 5 1 recurrence altered.plan = false := by decide +kernel
example : Loop.check other 0 {pc} 5 1 recurrence (.pop :: altered.plan) = false := by decide +kernel
example : altered.compatible 6 254 1 = false := by decide +kernel
example : altered.compatible 6 255 0 = false := by decide +kernel
example : Loop.keep 5 (invUpdate.body [0,1,2,3,4,5]) invUpdate.plan = false := by decide +kernel
end {SCOPE}
"""


def replay(text):
    root = checked.ROOT
    subprocess.run(["lake", "build", "FormalEVM.ThreePool.Math.Auto",
                    "FormalEVM.ThreePool.Math.Kernel"], cwd=root, check=True)
    with TemporaryDirectory(dir=checked.WORK) as folder:
        src = Path(folder) / "Relinked.lean"
        src.write_text(text)
        env = checked.verify.environment(folder)

        def run(*cmd):
            p = subprocess.run(cmd, cwd=root, env=env, text=True, capture_output=True)
            if p.returncode:
                raise RuntimeError(p.stdout + p.stderr)
            return p.stdout

        lean = run("lean", "--trust=0", f"--root={folder}", "-o", src.with_suffix(".olean"), src)
        for thm in ("compiled", "deny", "invariantD", "solveY"):
            name = re.escape(f"{SCOPE}.{thm}")
            found = re.findall(fr"^'{name}' depends on axioms: \[([^\]]*)\]$", lean, re.M)
            if f"'{SCOPE}.{thm}' does not depend on any axioms" in lean.splitlines():
                continue
            if len(found) != 1 or set(found[0].split(", ")) - checked.verify.ALLOWED:
                raise RuntimeError(lean[:1000])
        if "replaying Relinked" not in run("leanchecker", "-v", "Relinked").splitlines():
            raise RuntimeError("no replay for linked solvers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--invariant", type=Path, default=EXAMPLES/"Invariant.fem")
    parser.add_argument("--reserve", type=Path, default=EXAMPLES/"Reserve.fem")
    parser.add_argument("--baseline", action="store_true", help="disable search for cheaper schedules")
    parser.add_argument("--out", type=Path, help="keep the solver certificate and candidate runtime")
    args = parser.parse_args()
    updates = compile_updates((args.invariant, args.reserve), optimize=not args.baseline)
    code, labels, _ = three_pool.runtime(updates=updates)
    proof = certificate(code, labels, updates) + controls()
    replay(proof)
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        (args.out/"runtime.hex").write_text(code.hex()+"\n")
        (args.out/"Relinked.lean").write_text(proof)
    print("Kernel replayed D and y plus rejection handler inside", len(code), "runtime bytes.")
    print("D entry", labels["getD"], "y entry", labels["solveY"], "reject", labels["reject"])
    print("A different valid recurrence failed linkage. Also checked bytes, schedule, cap, tolerance, argument order.")


if __name__ == "__main__":
    main()
