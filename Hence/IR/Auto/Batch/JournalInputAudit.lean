import Hence.IR.Auto.Batch.JournalClosed

/-! Bind coverage to the participant set and admission premises of the two
    prefix rules. No receipt, touched storage key or child trace is an input. -/
namespace Hence.IR.Auto.Batch.JournalReplay.Participants
open World World.Execution ServiceReplay ProjectReplay

variable (d : Option Deployment) (token : Address) (books : List Book)
  (key : Nat) (accepts : ExceptionSet) [DecidablePred accepts]
  (fs : List Dynamic.Field) (cost : Nat) (xs : List Request)

def inputCheck : Bool :=
  d.any fun a =>
    let who := derive token books xs
    ready who books &&
      (Admission.check (.decoded fs cost) a who token books key accepts xs ||
       Admission.check .handoff a who token books key accepts xs)

def InputAudit : Prop :=
  ∃ a, d = some a ∧
    let who := derive token books xs
    ready who books = true ∧
      (Admission.check (.decoded fs cost) a who token books key accepts xs = true ∨
       Admission.check .handoff a who token books key accepts xs = true)

variable {d token books key accepts fs cost xs}

theorem inputAudit (ok : inputCheck d token books key accepts fs cost xs = true) :
    InputAudit d token books key accepts fs cost xs := by
  obtain ⟨a,image,test⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨domain,policy⟩ := Bool.and_eq_true_iff.mp test
  exact ⟨a,image,domain,Bool.or_eq_true_iff.mp policy⟩

end Hence.IR.Auto.Batch.JournalReplay.Participants
