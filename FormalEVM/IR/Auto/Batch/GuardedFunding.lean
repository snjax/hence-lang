import FormalEVM.IR.Auto.Batch.PairGatedSeries

/-! Compute the solvency premise of a gated series for concrete inputs.
    Check the next payment against the settlement of the preceding prefix.
    No return data or balances are supplied in the request list. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World.Execution
attribute [local irreducible] run

/-- The final call need not be executed to establish funding. An unavailable
    prefix fails closed, while a REVERT still has a well-defined settlement. -/
def funded (j : State) : List Request → Bool
  | [] => true
  | i :: rest => decide (i.payable j) && (rest.isEmpty ||
    (run (i.credit j) i.frame).any fun o => funded (i.settle j o) rest)

theorem funded.payable {j k : State} {before after : List Request} {i : Request} {qs : List RecordedCall}
    (ok : funded j (before ++ i :: after) = true)
    (played : driveJournal j before = some (qs,k)) : i.payable k := by
  induction before generalizing j qs with
  | nil =>
    cases played
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  | cons h t ih =>
    have nonempty : (t ++ i :: after).isEmpty = false := by cases t <;> rfl
    simp only [List.cons_append,funded,Bool.and_eq_true,decide_eq_true_eq,
      nonempty,Bool.false_or] at ok
    simp only [driveJournal,ok.1,not_true_eq_false,ite_false,bind,Option.bind,pure,Pure.pure] at played
    cases ran : run (h.credit j) h.frame with
    | none => rw [ran] at played; contradiction
    | some o =>
      rw [ran] at played
      rw [ran] at ok
      cases tail : driveJournal (h.settle j o) t with
      | none => simp [tail] at played
      | some pair =>
        obtain ⟨_,_⟩ := pair
        simp only [tail] at played
        cases played
        exact ih ok.2 tail

end FormalEVM.IR.Auto.ServiceReplay

namespace FormalEVM.IR.Auto.Batch.PairProxy
open World.Execution ServiceReplay

def funding (addr : World.Address) (j : State) (xs : List ServiceReplay.Request) : Bool :=
  xs.all (fun i => i.opening.isSome && i.frame.codeAt == addr && i.frame.owner == addr) &&
    ServiceReplay.funded j xs

theorem PayableRequests.ofFunding {addr : World.Address} {j : State} {xs : List ServiceReplay.Request}
    (ok : funding addr j xs = true) : PayableRequests addr j xs := by
  simp only [funding,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  refine ⟨fun i mem => ⟨(ok.1 i mem).1.1,(ok.1 i mem).1.2,(ok.1 i mem).2⟩,?_⟩
  intro before i after qs k eq played
  exact funded.payable (after := after) (eq ▸ ok.2) played

end FormalEVM.IR.Auto.Batch.PairProxy
