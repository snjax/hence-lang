import full.Link

namespace Proof.Return
open AMM AMM.Newton Curve3Pool
open Dispatch (flag M)
set_option maxHeartbeats 4000000
set_option maxRecDepth 90000

theorem insufficient (e : Frame) (s b m : Store) (tail : List Nat) (j : Coin)
    (dest : m 512 = 7694) (index : e.d.load 36 = j.val)
    (le : b (416+32*j.val) ≤ m 1152) (size : b (416+32*j.val) < Proof.Guard.cap) :
    epilogue e m s (saved b tail) = .revert := by
  have valid : flag (j.val < 3) = 1 := by simp [flag,j.isLt]
  have go (r : Result) : AMM.check 1 r = r := by rfl
  obtain ⟨balance,y,_⟩ := reload j b (put m 0 (m 1152)) (m 1152)
  rw [resume,dest,restore,firstIndex,index,valid,go,amount,balance,y]
  have lt : b (416+32*j.val) < M := lt_trans size (by decide)
  rw [checkedMinus _ _ _ lt]
  split
  · rfl
  · rw [checkedMinus _ _ _ (by omega),ite_eq_left (by omega)]

-- The last instruction of the Newton loop is followed by two POPs
-- and a jump into the appended block. Execute the five opcodes, then
-- JUMPDEST. Run the guard on the byte slice reached by this jump.
def entry : Program := ⟨blocksFrom "full/curve.runtime.hex" "7190:7 19173:468",0,0,0⟩

def intoGuard (e : Frame) : Step := fun bytes stack m s logs =>
  match Guard.exec m (bytes.take 454) stack with
  | .ok t => AMM.run code e 393 (bytes.drop 454) t m s logs
  | .revert => atPC 19169 4 e m s []
  | .invalid => .unsupported

def fromLoop (e : Frame) (m s : Store) (stack : List Nat) :=
  let next := AMM.step entry e
  next (next (next (next (next (next (intoGuard e))))))
    (Dispatch.fetch entry.blocks 7190) stack m s []

theorem linked (e : Frame) (m s : Store) (x y : Nat) (stack : List Nat) :
    fromLoop e m s (x::y::stack) = Proof.Curve.continueQuote e m s stack := by
  have codeEq : (Dispatch.fetch entry.blocks 19173).tail.take 454 = Artifact.fragment := by
    decide +kernel
  change intoGuard e (Dispatch.fetch entry.blocks 19173).tail stack m s [] = _
  unfold intoGuard Proof.Curve.continueQuote
  rw [codeEq]
  rfl
end Proof.Return

namespace Proof.Curve
open Curve3Pool
set_option maxHeartbeats 5000000

-- Neither a successful subtraction nor any precision premise about d,v
-- is assumed. All six distinct directed pairs are covered.
theorem totalQuote (p : Pool) (q : Request) (d v : Nat)
    (e : AMM.Frame) (m b s : AMM.Store) (x y : Nat) (tail : List Nat)
    (state : QuoteFrame p q d v e m b s) (ne : q.i ≠ q.j)
    (fee : q.fee ≤ _root_.Curve.feeBase) :
    let r := Return.fromLoop e m s (x::y::Return.saved b tail)
    let u := pack (order p q) d v
    if Guard.valid u ∧ v+1 ≤ normalized p q.j then
      ∃ n, r = .ok s [n] [] ∧ quote p q n
    else r = .revert := by
  rw [Return.linked]
  dsimp only
  by_cases le : v+1 ≤ normalized p q.j
  · rcases quotePath p q d v e m b s tail state ne le fee with good | bad
    · rw [ite_eq_left ⟨good.1,le⟩]
      exact good.2
    · rw [ite_eq_right (by simp [bad.1])]
      exact bad.2
  rw [ite_eq_right (by simp [le])]
  have h := (Artifact.executed m (Return.saved b tail)).1
  rw [extract (o := order p q) ne state.solver] at h
  unfold continueQuote
  rw [h]
  by_cases ok : Guard.valid (pack (order p q) d v) = true
  · rw [ite_eq_left ok]
    simp only [Guard.valid,Bool.and_eq_true] at ok
    have bound := (of_decide_eq_true ok.1.1).2.2.2.2.2.1
    exact Return.insufficient e s b m tail q.j state.address state.index
      (by rw [state.reserve,state.solver.virtual]; omega)
      (by rw [state.reserve]; exact bound)
  · rw [ite_eq_right ok]
end Proof.Curve
