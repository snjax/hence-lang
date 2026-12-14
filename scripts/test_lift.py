"""Check the lifter against independently changed runtime bytes and policies."""
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import three_pool, lift


def check(code, pc, change, name, expected, alternative):
    # Extract exactly the same shape as the linked block, with the true return
    # and rejection PCs. Expose different bytes to the lifter and to Lean.
    bad = bytearray(code)
    bad[pc + 1] = change
    path, other = lift.trace(code, pc), lift.trace(bad, pc)
    assert path != other
    witness = """
  let s : Storage.State := {current := id}
  let i : Input := ⟨[],0⟩
  have bad := h (fun _ => 0) i {} s (fun _ d _ => d = write 32 6) rfl
  change write 32 7 = write 32 6 at bad
  exact (by decide +kernel : write 32 7 ≠ write 32 6) bad
""" if name == "WrongSlot" else """
  let i : Input := ⟨write 4 0 ++ write 32 2,0⟩
  let data := fun off => if off = 4 then 2 else words i off
  have agrees : data = words i := by
    funext off
    unfold data
    split
    · subst off
      decide +kernel
    rfl
  have bad := h data i {} {} (fun rev _ _ => rev = false) rfl
  change (1 = 0 → false = false) ∧ (1 ≠ 0 → true = false) at bad
  exact Bool.noConfusion (bad.2 (by decide))
"""
    return f"""
namespace {name}
def original : Trace := {path}
def changed : Trace := {other}
def altered := code.set {pc+1} {change}
def wantedField : FieldRead Pool := {expected}
def alternateField : FieldRead Pool := {alternative}

-- The old hint no longer matches. The new hint matches the new bytes.
example : original.check altered (jumpdests code) {pc} = false := by
  rw [destinations]; decide +kernel
example : changed.check altered (jumpdests code) {pc} = true := by
  rw [destinations]; decide +kernel
example : semantics [wantedField] [original] := by replay_reads
example : semantics [alternateField] [changed] := by replay_reads

-- Exhibit a concrete contradiction, independent of the tactics available.
example : ¬ Implements wantedField changed := by
  intro h
{witness}
end {name}
"""


def main():
    code, labels, _ = three_pool.runtime()
    for raw in ("005b", "600056", "61ff", "57", "3356"):
        try:
            lift.trace(bytes.fromhex(raw), 0)
        except ValueError:
            continue
        raise AssertionError(f"unexpected partial lift of {raw}")
    src = """import FormalEVM.ThreePool.Reads
namespace FormalEVM.ThreePool
open EVM IR.Auto.WP IR.Auto.Surface DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 340000
"""
    src += check(code, labels["fee.body"], 7, "WrongSlot",
                 'scalar "fee" 6 .uint (·.fee)', 'scalar "fee" 7 .uint (·.fee)')
    src += check(code, labels["coins.body"], 2, "WrongSize",
                 'array "coins" 0 3 .address (·.coins.get)', 'array "coins" 0 2 .address (·.coins.get)')
    src += "end FormalEVM.ThreePool\n"
    with TemporaryDirectory(dir=ROOT / ".work") as tmp:
        f = Path(tmp) / "Changed.lean"
        f.write_text(src)
        subprocess.run(["lean", "--trust=0", f], check=True, cwd=ROOT,
                       env=dict(os.environ, LEAN_PATH=str(ROOT/".lake/build/lib/lean")))
    print("Checked original and changed traces, two replaced policies and five invalid lifts.")


if __name__ == "__main__":
    main()
