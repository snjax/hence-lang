import FormalEVM.Flash.Allowance.Boot

namespace FormalEVM.Flash.Allowance
open EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

def nonzero (n : Nat) := (write 32 n).countP (· != 0)

private theorem byteCost (bs : Bytes) (start : Nat) :
    bs.foldl (fun acc b => acc + if b = 0 then 4 else 16) start =
      start + 4 * bs.length + 12 * bs.countP (· != 0) := by
  induction bs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.length_cons,List.countP_cons]
    by_cases z : x = 0 <;> simp [z] <;> omega

/-- Intrinsic gas for a creation with no access list. -/
theorem intrinsic (n : Nat) : Deployment.base (init n) = 55898 + 12 * nonzero n := by
  rw [Deployment.base,length,init,List.foldl_append,byteCost,write_length]
  rw [show loader.foldl (fun acc b => acc + if b = 0 then 4 else 16) 0 = 2756 by decide +kernel]
  unfold nonzero
  rw [show words 208 = 7 by decide]
  omega

/-- Zero writes no new state. Every other amount pays the same cold SSTORE. -/
theorem price (n : Nat) :
    paid n = if n = 0 then 87287 else 107187 + 12 * nonzero n := by
  rw [paid,intrinsic,Grant.price.2.2.2,replyGas]
  by_cases z : n = 0
  · subst n; decide +kernel
  · rw [ite_eq_right z,ite_eq_right z]
    omega

theorem totalBound (n : Nat) : paid n ≤ 107571 := by
  have count : nonzero n ≤ 32 := by
    unfold nonzero
    exact Nat.le_trans List.countP_le_length (by simp)
  rw [price]
  split <;> omega

end FormalEVM.Flash.Allowance
