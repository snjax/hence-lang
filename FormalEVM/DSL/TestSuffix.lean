import FormalEVM.DSL.Guards

namespace FormalEVM.DSL

/-- A list of checks may also follow a view call. Keep the actual
    responses for the checks and the final result. -/
def Rule.allows (ctx : Context) : Rule → Bool
  | ⟨[],.check e⟩ => (e.eval ctx).isSome
  | ⟨[],.require e none⟩ => e.eval ctx == some 1
  | _ => false

variable {c : Context} {f : Frame} {rs : List Rule}

private theorem test_one {r : Rule} (test : r.isTest = true) (live : f.stopped = none) :
    Frame.step c f r = some (if r.allows {c with responses := f.responses} then f else f.fail) := by
  rcases r with ⟨guards,clause⟩
  cases guards with
  | cons => cases clause <;> simp [Rule.isTest] at test
  | nil =>
    cases clause with
    | check e => simp [Frame.step,live,enabled,Frame.apply,Rule.allows]; rfl
    | require e reason =>
      cases reason with
      | some => contradiction
      | none =>
        simp [Frame.step,live,enabled,Frame.apply,Rule.allows,Failure.fromNotice]
        cases e.eval {c with responses := f.responses} with
        | none => rfl
        | some n => cases n with
          | zero => rfl
          | succ n => cases n <;> rfl
    | _ => contradiction

theorem Frame.checks_fold (tests : rs.all Rule.isTest = true) (live : f.stopped = none) :
    rs.foldlM (Frame.step c) f =
    some (if rs.all (Rule.allows {c with responses := f.responses}) then f else f.fail) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at tests
    rw [List.foldlM_cons,test_one tests.1 live]
    cases pass : r.allows {c with responses := f.responses} with
    | true => simpa [pass] using ih tests.2
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,List.all_cons,pass,Bool.false_and]
      exact Frame.stopped_fold rfl

def Method.testResult (m : Method) (rs : List Rule) (c : Context) : Result :=
  if rs.all (Rule.allows c) then
    match m.outputValue c with
    | some n => .success n
    | none => .failure .empty
  else .failure .empty

def Method.finish (m : Method) (c : Context) (rs : List Rule) (f : Frame) : Option Plan := do
  let g ← rs.foldlM (Frame.step c) f
  if g.pending.isEmpty then return g.close m c
  else none

theorem Method.finish_checks (m : Method) (tests : rs.all Rule.isTest = true)
    (trace : List Effect) (pending : List Reply) (seen : List Nat) :
    m.finish c rs {trace,pending,responses := seen} =
    if pending.isEmpty then some {trace,result := m.testResult rs {c with responses := seen}}
    else none := by
  unfold finish
  rw [Frame.checks_fold tests rfl]
  cases pending <;> cases pass : rs.all (Rule.allows {c with responses := seen}) <;>
    simp [pass,testResult,Frame.close,Frame.fail,underfunded] <;> rfl

theorem Method.finish_stopped (m : Method) (stopped : f.stopped.isSome = true) :
    m.finish c rs f = if f.pending.isEmpty then some (f.close m c) else none := by
  simp [finish,Frame.stopped_fold stopped]

end FormalEVM.DSL
