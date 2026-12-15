import FormalEVM.IR.Auto.Batch.Accounts
import FormalEVM.DSL.Fixed.Transfer
import FormalEVM.IR.Auto.UpdateReplay

namespace FormalEVM.IR.Auto.Batch.Accounts
open EVM DSL.Fixed FrameProof

variable {σ : Type} {cols : Columns σ} {a b : σ} {s t : Storage.State}
  {sender to : Nat}

/-- The full storage and DSL maps are both updated in the same order.
The two slots may be equal. Individual debits are internal to the action. -/
def Transfer (cols : Columns σ) (sender to : Nat) (a b : σ) (s t : Storage.State) :=
  t.logs = s.logs ∧ cols.total b = cols.total a ∧
  ∃ paid credited,
    t.current = assign (assign s.current (LP.units sender) paid) (LP.units to) credited ∧
    cols.balance b = assign (assign (cols.balance a) sender paid) to credited ∧
    paid < modulus ∧ credited < modulus

theorem Transfer.ready (ok : Transfer cols sender to a b s t) (rep : Ready cols a s) :
    Ready cols b t := by
  obtain ⟨_,supply,x,y,slots,funds,hx,hy⟩ := ok
  have apart : ∀ k, 1 ≠ LP.units k := by intro k; unfold LP.units; omega
  refine ⟨?_,?_,supply.symm ▸ rep.fits,?_⟩
  · rw [supply,slots]
    simp only [assign,ite_eq_right (apart _),rep.shares]
  · intro k h
    rw [slots, funds]
    simp [assign, LP.units, show s.current (2+k) = _ from rep.funds k h]
  · intro k h
    rw [funds]
    unfold assign
    split
    · exact hy
    split
    · exact hx
    exact rep.widths _ h

theorem sameKey (k l : Nat) : LP.units k = LP.units l ↔ k = l := by simp [LP.units]

end FormalEVM.IR.Auto.Batch.Accounts
