import FormalEVM.ThreePool.Math.Close
import FormalEVM.ThreePool.Math.Cleanup

namespace FormalEVM.ThreePool.Math
open IR.Checked
open EVM IR.Region
open DSL.ThreePool.Math (iterate)

/-- Position independent certificate for the complete loop. -/
def loop (c : Bytes) (reject entry : Nat) (ops : List Op) (depth : Nat) (inv : Bool) : Bool :=
  let branch := Ops.stop reject (entry+1) ops
  decide (entry ∈ jumpdests c) && sees c entry [.op 0x5b] &&
  Ops.check c reject (entry+1) depth ops &&
  advance c branch entry && sees c (nextPC branch entry) (clean inv)

/-- The gas charge includes the final dynamic return jump. A failed arithmetic
    operation stops the count at the caller's common reject label instead. -/
def loopGas (reject entry : Nat) (p : Params) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, v =>
    1 + (Ops.gas reject p.ops (p.input (k+1) v) +
      ((p.step v).map fun w =>
        advanceFee entry + if close v w ∨ k = 0 then cleanFee p.isD
                           else loopGas reject entry p k w).getD 0)

private theorem update (p : Params) (k v : Nat) :
    iterate p.step (k+1) v = (do
      let w ← p.step v
      if close v w ∨ k = 0 then some w else iterate p.step k w) := by
  rw [iterate]
  apply congrArg (fun f : Nat → Option Nat => p.step v >>= f)
  funext w
  by_cases h : close v w
  · rw [ite_eq_left (show v ≤ w+1 ∧ w ≤ v+1 from h),ite_eq_left (Or.inl h)]
    rfl
  · rw [ite_eq_right (show ¬ (v ≤ w+1 ∧ w ≤ v+1) from h)]
    by_cases zero : k = 0
    · subst k
      rw [ite_eq_left (Or.inr rfl)]
      rfl
    · rw [ite_eq_right (by simp [h,zero])]

variable {c : Bytes} {i : Input} {m : Bytes} {tail : List Nat}
  {reject ret entry v k : Nat} {p : Params}

theorem Params.depth (p : Params) : p.words.length ≤ 5 := by cases p <;> simp [words]

set_option maxHeartbeats 650000 in
theorem loopPath (valid : reject ∈ jumpdests c) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024)
    (body : loop c reject entry p.ops (2+p.words.length) p.isD = true)
    (pos : 0 < k) (bound : k ≤ 255) (words : Words (p.input k v)) :
    Returned c i m tail reject ret entry (p.input k v)
      (loopGas reject entry p k v) (iterate p.step k v) := by
  simp only [loop,Bool.and_eq_true,decide_eq_true_eq] at body
  obtain ⟨⟨⟨⟨dest,op⟩,start⟩,test⟩,done⟩ := body
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at op
  have width := p.depth
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    have len : (p.input (k+1) v).length = 2 + p.words.length := by simp only [Params.input,List.length_cons]; omega
    have run := Ops.path (i:=i) (m:=m) (tail:=ret::tail) (pc:=entry+1) (ops:=p.ops)
      valid (by simp; omega) words (by rw [len]; exact start)
    rw [Params.correct] at run
    rw [loopGas,update]
    refine Returned.before (dest:=entry+1) (ys:=p.input (k+1) v) (paid:=1) ?_
      (destination op.1 (by simp only [List.length_append,List.length_cons,len]; omega))
    refine Runs.after (stack:=fun w => w::p.input (k+1) v) run ?_
    intro w _ fit
    simp only [Params.input,words_cons] at fit
    obtain ⟨ww,wv,_,wc⟩ := fit
    have path := advancePath (i:=i) (m:=m) (k:=k) (tail:=p.words++ret::tail)
      (by simp; omega) (by omega) wv ww test dest
    by_cases stop : close v w ∨ k = 0
    · rw [ite_eq_left stop] at path
      simp only [ite_eq_left stop]
      exact ⟨ww,path.trans (cleanPath (p:=p) done target room w k)⟩
    · rw [ite_eq_right stop] at path
      simp only [ite_eq_right stop]
      have wk : k < modulus := Nat.lt_of_lt_of_le (show k < 255 by omega) (by decide)
      exact (ih (v:=w) (by omega) (by omega) (by simp [Params.input,wk,ww,wc])).before path

end FormalEVM.ThreePool.Math
