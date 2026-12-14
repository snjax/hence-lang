"""Generate independent Option / Flow pipelines and have Lean check each equality."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DEFAULTS = (5, 10, 20, 40, 80)

HEADER = """import FormalEVM.DSL.Fixed.Normalize
import FormalEVM.DSL.Checked
open FormalEVM.DSL.Fixed
open FormalEVM.DSL.Checked (mul)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1400000
set_option warningAsError true

def scale (x : Nat) := x / 10^18

def piece (x : Nat) : Option Nat := do
  let y ← mul x x
  return scale y

def resume (req : Request) (read : Reply → Nat → Option Nat) (x : Nat) : Flow Nat :=
  .call req fun r => liftM (read r x)
"""

# Negative controls keep the incorrect goal open, then use contradicting premises
# to finish. The main measured declaration below has no such premises.
CONTROLS = """
example (x : Nat) (f : Nat → Option Nat) (halt : False) :
    (liftM (f x) : Flow Nat) = .fail := by
  fail_if_success (normalize_fixed; done)
  contradiction

example (x : Nat) (halt : False) :
    (liftM ((piece x).bind piece) : Flow Nat) =
    Flow.bind (liftM (mul x x)) (fun y => liftM (piece y)) := by
  fail_if_success (normalize_fixed [piece,scale]; done)
  contradiction

example (x : Nat) (k : Nat → Flow Nat) (h : Flow.bind (liftM (piece x)) k = .fail) :
    Flow.bind (liftM (mul x x)) (fun y => k (scale y)) = .fail := by
  normalize_fixed [piece] at h
  exact h

example (k : Nat → Flow Nat) (msg : String) :
    Flow.bind (.reason msg) k = .reason msg ∧
    Flow.bind (liftM (none : Option Nat)) k = .fail := by
  constructor <;> normalize_fixed

-- A nested variant with open division on the input of a checked multiply.
def squareTwice (x : Nat) : Option Nat := do
  let u ← mul x x
  let v ← mul u u
  return v / 7

theorem nested (x : Nat) :
    (liftM ((squareTwice x).bind (fun y => squareTwice (scale y))) : Flow Nat) =
    Flow.bind (liftM (mul x x)) (fun a =>
      Flow.bind (liftM (mul a a)) (fun b =>
        Flow.bind (liftM (mul (scale (b / 7)) (scale (b / 7)))) (fun c =>
          Flow.bind (liftM (mul c c)) (fun d => .done (d / 7))))) := by
  normalize_fixed [scale,squareTwice]

#print axioms nested
"""


def benchmark(n: int) -> str:
    steps = "\n".join(f"  let x{i+1} ← piece x{i}" for i in range(n))
    # Preserve the scale definition when elaborating the statement. Its body is
    # opened by the tactic, avoiding repeated exponent elaboration in the parser.
    rhs = f"(Flow.call req fun r => Flow.bind (liftM (read r (scale x{n}))) finish)"
    for i in reversed(range(n)):
        op = f"(scale x{i})" if i else "x0"
        rhs = f"(Flow.bind (liftM (mul {op} {op})) fun x{i+1} => {rhs})"
    return HEADER + f"""
def chain (x0 : Nat) : Option Nat := do
{steps}
  return x{n}

theorem evaluated (x0 : Nat) (req : Request)
    (read : Reply → Nat → Option Nat) (finish : Nat → Flow Nat) :
    Flow.bind (Flow.bind (liftM (chain x0)) (resume req read)) finish =
      {rhs} := by
  normalize_fixed [chain,piece,resume,scale]

#print axioms evaluated
"""


def run(tmp: Path, env: dict, name: str, source: str, theorem: str) -> dict:
    path = tmp / f"{name}.lean"
    meter = tmp / f"{name}.time"
    path.write_text(source)
    cmd = ["/usr/bin/time", "-o", meter, "-f", "%e %U %S %M", "lean", "--trust=0", path]
    p = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=120)
    if p.returncode:
        raise SystemExit(p.stdout + p.stderr)
    prefix = f"'{theorem}' depends on axioms: ["
    axioms = p.stdout.strip()
    if not (axioms.startswith(prefix) and axioms.endswith("]") and
            set(axioms[len(prefix):-1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}):
        raise SystemExit(f"Unexpected axiom report: {axioms}")
    wall, user, sys, rss = meter.read_text().split()
    return dict(wall_s=float(wall), user_s=float(user), sys_s=float(sys), peak_rss_kib=int(rss))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="write the raw measurements here")
    parser.add_argument("--steps", type=int, nargs="+", default=DEFAULTS)
    args = parser.parse_args()
    if min(args.steps) < 1:
        parser.error("step counts must be positive")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(ROOT / ".lake/build/lib/lean"), LC_ALL="C")
    subprocess.run(["lake", "build", "FormalEVM.DSL.Fixed.Normalize", "FormalEVM.DSL.Checked"],
                   cwd=ROOT, env=env, check=True)
    measurements = []
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp), env, "Controls", HEADER + CONTROLS, "nested")
        for n in args.steps:
            row = dict(steps=n, **run(Path(tmp), env, f"Chain{n}", benchmark(n), "evaluated"))
            measurements.append(row)
            print(row, flush=True)
    if args.json:
        result = dict(toolchain=(ROOT / "lean-toolchain").read_text().strip(), threads=1,
                      command="python3 scripts/test_fixed_normalize.py --steps " +
                              " ".join(map(str, args.steps)),
                      scope="Fresh lean --trust=0 process including imports, elaboration and kernel checking",
                      measurements=measurements)
        args.json.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
