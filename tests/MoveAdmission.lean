import Hence.IR.Auto.Batch.MoveAdmission

namespace Hence.Tests.MoveAdmission
open DSL.Fixed IR.Auto.Batch.Timed.Calls.MoveForecast

def attempt (q : Request) (stop : Flow (Result Unit)) : Flow (Result Unit) :=
  .call q fun
    | .returned [_] => .reason "local refusal"
    | _ => stop

example (q : Request) (valid : q.method.accepts q.args = true) :
    Covered (fun a => a = q) (checked (attempt q .fail)) :=
  checked_covered (P := fun a => a = q) ⟨rfl, valid, rfl, fun _ _ => trivial⟩ (fun _ h _ => h)

example (q : Request) (p : Request → Prop) :
    ¬(attempt q (.reason "handler")).StrictCalls p := by
  simp [attempt, Flow.StrictCalls]

example (q : Request) (ok : Request → Prop) :
    ¬Covered ok (checked (attempt q (.reason "handler"))) := by
  simp [attempt, checked, IR.Auto.Batch.Timed.Calls.ReadForecast.stops, Covered]

end Hence.Tests.MoveAdmission
