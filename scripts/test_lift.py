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


def check_write(code, start, offset, replacement, idx, name, key):
    """Even a newly inferred trace which fits the new bytes must preserve the DSL."""
    changed = bytearray(code)
    changed[start + offset] = replacement
    before = lift.trace(code, start, effects=True)
    after = lift.trace(changed, start, effects=True)
    assert before != after
    comparisons = 'IR.Checked.Plain.word,Proof.flag_zero,' if '(.binary .lt)' in after else ''
    return f"""
namespace {name}
open IR.Auto.FrameProof DSL.Fixed
def original : IR.Auto.FrameProof.Flow := {before}
def changed : IR.Auto.FrameProof.Flow := {after}
def altered := code.set {start + offset} {replacement}
-- The body starts after taking the lock and must finish with no return data.
example : original.check altered (jumpdests code) true false {start + 4} = false := by
  rw [destinations]; decide +kernel
example : changed.check altered (jumpdests code) true false {start + 4} = true := by
  rw [destinations]; decide +kernel

example : ¬ IR.Auto.FrameProof.Implements storage methods[{idx}] changed := by
  let a : Pool := {{owner := 1, coins := zeros, token := 2, fee := 7, adminFee := 3,
                   initialA := 2, futureA := 2, feeDeadline := 23, ownerDeadline := 9, killDeadline := 12}}
  let s : Storage.State := {{current := overlay (storage a) (fun _ => 0)}}
  have rep : Fits storage a s := by simp [Fits,s,cover]
  intro h
  have eq := h {{ledger := {{state := {{}}}}}} ⟨0,0,1,0,[],0,false⟩ a s rep
  simp [changed,IR.Auto.FrameProof.Flow.eval, Op.exec,World.Execution.context,
    {comparisons}Storage.State.touch,
    stored,IR.Auto.FrameProof.logs,storeOverlay,cover,IR.Auto.FrameProof.Agrees,
    methods,Endpoint.admit,action,Header.accepts,Header.layout,DSL.Fixed.accepts,
    applyArgs,DSL.Fixed.require,Bind.bind,Pure.pure,DSL.Fixed.Flow.bind,commit,
    params,message,storage,a,s,overlay,zeros] at eq
  exact (by decide : {key[1]} ≠ {key[2]}) (congrFun eq {key[0]})
end {name}
"""


def memory_branch():
    # Same two log paths as TestMemoryBranch.lean, including a fake
    # destination in PUSH data. Lean checks the jumpdest bitmap.
    code = bytes.fromhex("5257595fa000605b5b595fa100")

    def scan(body=code, budget=11):
        return lift.lift_emit.scan(body, 0, [3, None, 8, 42, 0], visited=(), fuel=budget,
                                   terminal=lift.STOP, ops=lift.OPS, effects=lift.EFFECTS,
                                   reject=lift.REJECT)

    hint, used = scan()
    assert used == 11 and hint.count(".branch 8") == 1
    assert ".log 1" in hint and ".log 0" in hint and hint.count(".msize") == 2
    for body, budget in ((code, 10), (code[:8] + bytes.fromhex("5b600856"), 16),
                         (code[:8] + lift.STOP, 16), (code[:4] + b"\xa4" + code[5:], 16),
                         (code[:11] + b"\xa4" + code[12:], 16)):
        try:
            scan(body, budget)
        except ValueError:
            continue
        raise AssertionError("invalid or over-budget memory path accepted")


def main():
    memory_branch()
    code, labels, _ = three_pool.runtime()
    for raw in ("005b", "600056", "61ff", "57", "3356"):
        try:
            lift.trace(bytes.fromhex(raw), 0)
        except ValueError:
            continue
        raise AssertionError(f"unexpected partial lift of {raw}")
    src = """import FormalEVM.ThreePool.Writes
import FormalEVM.ThreePool.Reads
namespace FormalEVM.ThreePool
open EVM IR.Auto.WP IR.Auto.Surface DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 340000
"""
    src += check(code, labels["fee.body"], 7, "WrongSlot",
                 'scalar "fee" 6 .uint (·.fee)', 'scalar "fee" 7 .uint (·.fee)')
    src += check(code, labels["coins.body"], 2, "WrongSize",
                 'array "coins" 0 3 .address (·.coins.get)', 'array "coins" 0 2 .address (·.coins.get)')
    src += "set_option maxHeartbeats 2000000\n"
    src += check_write(code, labels["revert_new_parameters.body"], 14, 15, 15,
                       "WrongDeadline", (14, 23, 0))
    src += check_write(code, labels["kill_me.body"], 22, 0, 22,
                       "WrongBit", (19, 0, 1))
    src += "end FormalEVM.ThreePool\n"
    with TemporaryDirectory(dir=ROOT / ".work") as tmp:
        f = Path(tmp) / "Changed.lean"
        f.write_text(src)
        subprocess.run(["lean", "--trust=0", f], check=True, cwd=ROOT,
                       env=dict(os.environ, LEAN_PATH=str(ROOT/".lake/build/lib/lean")))
    print("Lean rejected four changed semantics after re-lifting. Five malformed lifts refused.")


if __name__ == "__main__":
    main()
