import Hence.IR.Auto.ServiceJournal

/-! Lift rollback from an EVM frame to a transaction and a sequence of calls.
    The credited frame includes a provisional ETH transfer and prepayment.
    A failed funded transaction must lose exactly the consumed gas charge
    at its sender, even if nested transfers already returned successfully. -/
namespace Hence.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run project

namespace Request

/-- Includes intrinsic and access-list charges. Frame-only invocations do
    not pay a transaction fee. A reverted refund counter earns no credit. -/
def failureFee (i : Request) (o : Outcome) (a : Address) : Nat :=
  if a = i.frame.sender then (i.limit - o.gasLeft) * i.fee.getD 0 else 0

/-- Keep the transaction opening (including sender liveness), undo all
    execution effects, then compare net balances with the original ledger. -/
structure Uncommitted (i : Request) (j : State) (o : Outcome) : Prop where
  undo : i.settle j o = {i.before j with ledger :=
    {(i.before j).ledger with balance := (i.settle j o).ledger.balance}}
  storage : (i.settle j o).ledger.state.current = j.ledger.state.current
  balances : ∀ a, (i.settle j o).ledger.balance a + i.failureFee o a = j.ledger.balance a

theorem uncommitted {i : Request} {j : State} {o : Outcome} (pay : i.payable j)
    (failed : i.keep = false ∨ o.exit.success = false) : i.Uncommitted j o := by
  have post : (if i.keep then o.finish (i.before j) else i.before j) = i.before j := by
    rcases failed with h | h <;> simp [Attempt.finish,h]
  constructor
  · simp only [settle,post]
  · simp only [settle,post]
    exact (i.opened j).2
  · intro a
    have start : (i.enter j).ledger.balance = j.ledger.balance := by
      unfold Invocation.enter
      split <;> rfl
    simp only [settle,post,failureFee]
    cases fee : i.fee with
    | none => simp [before,fee,start]
    | some price =>
      simp only [payable,fee] at pay
      obtain ⟨_,opened,_,_,_,_,_,_,_,money⟩ := pay
      obtain ⟨opening,entered⟩ := Option.isSome_iff_exists.mp opened
      have gross : i.used o (i.before j) = i.limit - o.gasLeft := by
        simp [used,before,Invocation.enter,entered,Opening.enter,EVM.Storage.cappedRefund]
      rw [gross]
      by_cases same : a = i.frame.sender
      · simp only [before,fee,start,same,↓reduceIte,Option.getD_some]
        rw [Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel (Nat.sub_le _ _)]
        exact Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right ..) money)
      · simp [before,fee,start,same]

end Request

/-- Each tail starts at the settled state of its actual predecessor. The
    frame rule watches failed descendants of successful roots as well. -/
inductive Atomic : State → List Request → List RecordedCall → State → Prop
  | nil {j} : Atomic j [] [] j
  | cons {i : Request} {j o xs qs k}
      (pay : i.payable j) (ran : run (i.credit j) i.frame = some o)
      (tree : Rollback.OnFailure (i.credit j) i.frame o ∧
        Watched Rollback.OnFailure (i.credit j) (start (i.credit j) i.frame) o)
      (undo : i.keep = false ∨ o.exit.success = false → i.Uncommitted j o)
      (tail : Atomic (i.settle j o) xs qs k) :
      Atomic j (i::xs) (i.record j o::qs) k

theorem atomic {j k : State} {xs : List Request} {qs : List RecordedCall}
    (played : driveJournal j xs = some (qs,k)) : Atomic j xs qs k := by
  induction xs generalizing j qs with
  | nil =>
    cases played
    exact .nil
  | cons i xs ih =>
    rw [driveJournal] at played
    split at played
    · contradiction
    rename_i payable
    have pay := Decidable.of_not_not payable
    obtain ⟨o,ran,played⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨_,_⟩,rest,played⟩ := Option.bind_eq_some_iff.mp played
    cases played
    exact .cons pay ran (Rollback.tree ran)
      (Request.uncommitted pay) (ih rest)

end Hence.IR.Auto.ServiceReplay
