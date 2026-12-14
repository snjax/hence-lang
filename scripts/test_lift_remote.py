"""Check repeated strict reads, rejected mutations and ABI/locking obligations."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import three_pool, lift_remote


def rejects(code, start, **kwargs):
    try:
        lift_remote.trace(code, start, **kwargs)
    except ValueError:
        return
    raise AssertionError("accepted malformed helper or policy")


def controls():
    # The same sparse address can be a constant or a runtime operand.
    # Dynamic operands retain a divisibility side condition in Lean.
    gap = bytes.fromhex("602a61024052610240515f5260205ff3")
    dynamic = bytes.fromhex("602a305230515f5260205ff3")
    far = lift_remote.trace(gap, 0)
    variable = lift_remote.trace(dynamic, 0)
    assert ".word 18 " in far and ".mload " in far
    assert ".mstore " in variable and ".mload " in variable
    for pos in (4, 8):
        changed = bytearray(gap)
        changed[pos] += 1
        rejects(changed, 0)
    rejects(b"\x51" + gap, 0)
    rejects(b"\x5f\x52" + gap, 0)
    image, labels, _ = three_pool.runtime()
    view = labels["admin_balances.body"]
    write = labels["donate_admin_fees.body"]
    helper = labels["read"] + 1
    query = lift_remote.trace(image, view)
    action = lift_remote.trace(image, write, effects=True)
    assert query.count(".invoke ") == 1 and action.count(".invoke ") == 3
    rejects(image, write)
    rejects(image, view, effects=True)
    rejects(image, write, effects=True, fuel=20)
    rejects(image[:helper + 11], view)
    for pos in (helper, helper + 1, helper + 8, helper + 11, helper + 15, helper + 16):
        changed = bytearray(image)
        changed[pos] ^= 1
        rejects(changed, view)
        rejects(changed, write, effects=True)

    # A wrong selector still has a valid stack and a discoverable control flow.
    # Lean checks the byte comparison and the DSL calldata equality separately.
    pos = labels["funds"] + 2
    changed = bytearray(image)
    changed[pos] ^= 1
    assert query != lift_remote.trace(changed, view)
    wrong = int.from_bytes(changed[pos:pos + 4], "big")
    return f"""import FormalEVM.ThreePool.Remote
import FormalEVM.IR.Auto.Remote.Split
namespace FormalEVM.ThreePool
open EVM IR.Auto.FrameProof IR.Auto.FrameProof.Remote DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

example : Trace.check {list(gap)} [] {far} 0 = true := by decide +kernel
example : Trace.check {list(dynamic)} [] {variable} 0 = true := by decide +kernel

example (ws : List Nat) (base i j v : Nat) (ij : i ≠ j) :
    Sparse.get (Sparse.extend (Sparse.put ws (base+i) v) (base+j)) (base+j) =
      Sparse.get ws (base+j) := by simp [ij]

example (ws : List Nat) (base i j v : Nat) :
    Sparse.get (Sparse.extend (Sparse.put ws (base+i) v) (base+j)) (base+i) = v := by simp

example (n : Nat) (large : 3 < n) : Sparse.get (Sparse.put [] n 42) 3 = 0 := by
  simp [Nat.ne_of_gt large]

example (off : Nat) (bad : off % 32 ≠ 0) :
    ¬ Trace.eval (fun _ => 0) ⟨[],0⟩ {{}} 0 false (fun (_ : Result Unit) _ _ => True)
      (.mload .revert) [off] {{}} [] .fail := by simp [Trace.eval,bad]

example (off : Nat) (bad : off % 32 ≠ 0) :
    ¬ Trace.eval (fun _ => 0) ⟨[],0⟩ {{}} 0 false (fun (_ : Result Unit) _ _ => True)
      (.mstore .revert) [off,42] {{}} [] .fail := by simp [Trace.eval,bad]

example : surplusBody.check code (jumpdests code) {view} = true := by
  rw [destinations,fast_eq]; decide +kernel
example : surplusBody.check (code.set {pos} {changed[pos]}) (jumpdests code) {view} = false := by
  rw [destinations,fast_eq]; decide +kernel
example : donationBody.check (code.set {helper+8} 31) (jumpdests code) {write+4} = false := by
  rw [destinations,fast_eq]; decide +kernel
example : safeOp false .store → False := by simp [safeOp]

def req : Request := ⟨42,DSL.ThreePool.Assets.balanceOf,[1]⟩
def window (ret : Nat) := [42,28,36,0,32,ret]
def attempts (s mem : List Nat) :=
  Trace.eval (fun _ => 0) ⟨[],0⟩ {{}} 0 false (fun (_ : Result Unit) _ _ => True)
    (.invoke {labels["reject"]} {labels["surplus"]} .revert) s {{}} mem (.call req (fun _ => .fail))

example (scratch : List Nat) :
    attempts (window {labels["surplus"]}) (encoded req ++ scratch) := by
  rw [attempts,askStep]
  simp [asks,window,operands,readOK,Trace.eval,req,encoded,DSL.ThreePool.Assets.balanceOf,
    Header.accepts,Header.layout,Field.layout]
  all_goals decide +kernel

example : ¬attempts (window {labels["donation0"]}) (encoded req) := by
  intro h
  exact (by decide : window {labels["donation0"]} ≠ operands req {labels["surplus"]} []) h.2.1

example : ¬attempts (window {labels["surplus"]}) [{wrong},1] := by
  intro h
  exact (by decide +kernel : [{wrong},1] ≠ encoded req) h.2.2.1

example : ¬attempts [41,28,36,0,32,{labels["surplus"]}] (encoded req) := by
  intro h
  exact (by decide : [41,28,36,0,32,{labels["surplus"]}] ≠ operands req {labels["surplus"]} []) h.2.1

#print axioms remotes
#print axioms IR.Auto.FrameProof.Remote.askStep
#print axioms IR.Auto.FrameProof.Remote.Through.loadAligned
#print axioms IR.Auto.FrameProof.Remote.Through.storeAligned
#print axioms IR.Auto.FrameProof.Remote.Receipt.guarded
end FormalEVM.ThreePool
"""


def main():
    source = controls()
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        f = Path(tmp) / "ChangedRemote.lean"
        f.write_text(source)
        subprocess.run(["lean", "--trust=0", f], check=True, cwd=ROOT,
                       env=dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean")))
    print("Checked sparse memory, repeated reads, strict reply, calldata, target, lock and return labels.")


if __name__ == "__main__":
    main()
