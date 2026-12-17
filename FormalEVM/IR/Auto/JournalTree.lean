import FormalEVM.IR.Auto.ServiceVisits

/-! Keep the children of each actual execution for checks that depend on
the full history. In particular, a dynamic key scope can be inferred from
all receipts before validating the first nested entry. -/
namespace FormalEVM.IR.Auto.ServiceReplay.JournalTree
open World World.Execution Batch

abbrev Validator := FrameReplay.EntryCheck → Bool
abbrev Result := List RecordedCall × State × List Validator

/-- Capture the child tree and the same depth bound as FrameReplay.validates.
    The validator itself performs no execution, even when reused. -/
private def validator (fuel : Nat) (children : List (Kind × FrameReplay.Node)) : Validator :=
  fun check => children.all (FrameReplay.accepts check fuel)

def collect (j : State) : List Request → Option Result
  | [] => some ([],j,[])
  | i :: rest => do
    if ¬ i.payable j then none else
      let entry := i.credit j
      let a ← FrameReplay.run entry i.frame
      let (qs,k,trees) ← collect (i.settle j a.result) rest
      return (⟨entry,i.frame,a.result,i.keep⟩ :: qs,k,
        validator (i.frame.gas+1) a.children :: trees)

/-- Erasing the saved trees gives exactly the ordinary journal. The saved
    validators coincide pointwise with a fresh replay, including reverted
    and discarded subtrees. Failure also coincides, at any depth. -/
theorem collect_eq (j : State) (xs : List Request) :
    collect j xs = (driveJournal j xs).map fun (qs,k) =>
      (qs,k,qs.map fun q check => FrameReplay.validates check q.entry q.frame) := by
  induction xs generalizing j with
  | nil => rfl
  | cons i rest ih =>
    rw [collect,driveJournal]
    by_cases funded : i.payable j
    · simp only [funded,not_true_eq_false,ite_false,← FrameReplay.run_result,ih]
      cases ran : FrameReplay.run (i.credit j) i.frame with
      | none => rfl
      | some a =>
        simp only [Option.map_some,bind,Option.bind]
        cases driveJournal (i.settle j a.result) rest with
        | none => rfl
        | some tail =>
          simp only [pure,Pure.pure,Option.map_some,List.map_cons,Request.record]
          simp only [FrameReplay.validates,ran]
          rfl
    · simp [funded]

theorem sound {j k : State} {xs : List Request} {qs : List RecordedCall} {trees : List Validator}
    (ran : collect j xs = some (qs,k,trees)) :
    driveJournal j xs = some (qs,k) ∧
    ∀ fits, trees.all (· fits) = qs.all (fun q => FrameReplay.validates fits q.entry q.frame) := by
  rw [collect_eq] at ran
  obtain ⟨⟨_,_⟩,played,eq⟩ := Option.map_eq_some_iff.mp ran
  cases eq
  exact ⟨played,fun _ => by rw [List.all_map]; rfl⟩

end FormalEVM.IR.Auto.ServiceReplay.JournalTree
