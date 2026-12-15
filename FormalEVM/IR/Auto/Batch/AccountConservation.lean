import FormalEVM.IR.Auto.Batch.AccountDeploy
import FormalEVM.DSL.Conservation
import FormalEVM.DSL.Fixed.Bounds

/-! Infer conservation of a local book from the actual Fixed methods.
A finite support may include zero entries. The sum must agree for *every*
list without duplicates covering it, including any additional addresses. -/
namespace FormalEVM.IR.Auto.Batch.Accounts
open EVM DSL.Fixed

variable {σ : Type} {cols : Columns σ} {a : σ} {s : Storage.State}

theorem EmptyBook.issued (h : EmptyBook cols a) : Issued cols a := by
  unfold Issued
  have balances := congrArg Prod.fst h.2
  dsimp only at balances
  rw [h.1,balances]
  exact Sum.zero

def physical (s : Storage.State) (k : Nat) :=
  if k < 2^160 then s.current (LP.units k) else 0

theorem Ready.physicalSum (h : Ready cols a s) (ok : Issued cols a) :
    Sum (s.current 1) (physical s) := by
  have eq : physical s = cols.balance a := by
    funext k
    unfold physical
    split
    · exact h.funds k ‹_›
    · exact (ok.2 k (by omega)).symm
  rw [eq,h.shares]
  exact ok

/-- A move is the composition of two resizing steps. The second
uses the intermediate balance even when sender and recipient coincide. -/
theorem Sum.transfer {funds : Nat → Nat} {supply sender to n : Nat}
    (prev : Sum supply funds) (src : sender < 2^160) (dst : to < 2^160) :
    Optional (Sum supply) (transferUnits funds sender to n) := by
  have bound : funds sender ≤ supply := prev.1.bound sender
  unfold transferUnits
  refine Optional.chain Optional.exactSub ?_
  intro paid debit
  have mid := prev.resize (amount := paid) (total := supply - n) src (by omega)
  refine Optional.chain Optional.exactAdd ?_
  intro credited credit
  exact Optional.ret (mid.resize dst (by
    rw [credit.1, Nat.add_comm _ n, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_trans debit.2 bound)]
    try rfl))

/-- Reuse the primitive bind rules and check exact supply deltas, including
underflow premises, on all successful branches of every action. -/
macro "verify_supply " table:ident " using " cols:ident : tactic =>
  `(tactic| verify_bounds_by $table:ident with [Issued,$cols:ident,Field.Denote,Atom.Denote]
      using derive_with [Optional.exactAdd,Optional.exactSub,Sum.transfer (by assumption) (by omega) (by omega)] finish (
        first | assumption | (apply Sum.resize; all_goals first | assumption | omega)))

end FormalEVM.IR.Auto.Batch.Accounts
