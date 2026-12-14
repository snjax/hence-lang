import FormalEVM.Flash.Accounting

namespace FormalEVM.Flash.Client
open DSL.Examples.Token
open Loan (fee owed)
variable [ClientSite]
attribute [local simp high] borrowerNonzero borrowerNZ borrowerDistinct poolDistinct
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

/-- The visible economic conditions for the concrete borrower. -/
structure Solvent (s : DSL.State) (n : Nat) : Prop where
  positive : n ≠ 0
  cash : n ≤ s (bal 256)
  premium : fee n ≤ s (bal borrowerId)
  allowed : n + fee n ≤ s permit

variable {s : DSL.State} {n : Nat}

private theorem debit (pre : Reachable s) (word : n < EVM.modulus)
    (enough : n ≤ s (bal borrowerId)) (allowed : n ≤ s permit) :
    ∃ t, V1.Child s "transferFrom" [borrowerId,256,n] t ∧ Reachable t ∧
      t (bal borrowerId) = s (bal borrowerId) - n ∧ t (bal 256) = s (bal 256) + n ∧
      s permit - n ≤ t permit := by
  let t := DSL.move (spend s borrowerId 256 n) (bal borrowerId) (bal 256) n
  let logs : List DSL.Effect := [.log "Transfer" [borrowerId,256,n]]
  have auth : n ≤ s (limit borrowerId 256) := allowed
  have step : DSL.Examples.Token.admits "transferFrom" (fromContext s borrowerId 256 256 n false)
      [] ⟨.success 1,logs⟩ t := by
    apply (transferFrom_iff pre.valid.1 (by decide) borrowerBound (by decide) word).mpr
    refine ⟨?_,by simp [fromNext,auth,enough,t]⟩
    by_cases free : n = 0 ∨ s (limit borrowerId 256) = unlimited <;>
      simp [logs,fromPlan,sendPlan,enough,auth,free]
  refine ⟨t,⟨logs,step⟩,.call pre step,?_⟩
  unfold t spend
  dsimp only
  split <;> simp [DSL.move,DSL.credit,DSL.replace,permit,bal,limit]

theorem Solvent.payments (h : Solvent s n) (pre : Reachable s) (word : n < EVM.modulus) :
    ∃ t v u, V1.Child s "transfer" [borrowerId,n] t ∧ V1.Child t "transferFrom" [borrowerId,256,n] v ∧
      V1.Child v "transferFrom" [borrowerId,256,fee n] u ∧ u (bal 256) = owed s n := by
  let t := DSL.move s (bal 256) (bal borrowerId) n
  let logs : List DSL.Effect := [.log "Transfer" [256,borrowerId,n]]
  have step : DSL.Examples.Token.admits "transfer" (sendContext s 256 borrowerId n false) []
      ⟨.success 1,logs⟩ t := by
    apply (transfer_iff pre.valid.1 (by decide) borrowerBound word).mpr
    simp [sendPlan,sendNext,h.cash,logs,t]
  have valid : Reachable t := .call pre step
  have borrower : t (bal borrowerId) = s (bal borrowerId) + n := by
    simp [t,DSL.move,DSL.credit,DSL.replace,bal]
  have owner : t (bal 256) = s (bal 256) - n := by
    simp [t,DSL.move,DSL.credit,DSL.replace,bal]
  have same : t permit = s permit := by
    simp [t,DSL.move,DSL.credit,DSL.replace,bal,permit,limit]
  have allowed := h.allowed
  have premium := h.premium
  obtain ⟨v,principal,valid',x,y,left⟩ := debit valid word (by omega) (by omega)
  obtain ⟨u,feePaid,_,_,last,_⟩ := debit valid' (Loan.feeWord word) (by omega) (by omega)
  refine ⟨t,v,u,⟨logs,step⟩,principal,feePaid,?_⟩
  rw [last,y,owner,Nat.sub_add_cancel h.cash]
  rfl

end FormalEVM.Flash.Client
