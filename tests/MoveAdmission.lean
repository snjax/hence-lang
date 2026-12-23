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
  simp [attempt, checked, IR.Auto.Batch.Timed.Calls.ReadForecast.stops, Covered, Admits]

-- The same admissibility checker covers a local refusal and a refusal
-- by a peer. Neither one needs a successful forecast as a hypothesis.
example (q : Request) (valid : q.method.accepts q.args = true) :
    Admits (fun _ => true) (fun a => a = q) (attempt q .fail) :=
  program_admitted (P := fun a => a = q) ⟨rfl,valid,rfl,fun _ _ => trivial⟩ (fun _ h _ => h)

-- A reachable success cannot erase an unmet terminal obligation.
example (q : Request) (ok : Request → Prop) :
    ¬Admits (fun _ : Unit => false) ok (.call q fun
      | .returned [1] => .done ⟨(),[],[]⟩
      | _ => .fail) := by
  intro h
  have bad := h.2 1 (.inr rfl)
  contradiction

#print axioms Hence.IR.Auto.Batch.Timed.Calls.MoveForecast.fundRows
end Hence.Tests.MoveAdmission
