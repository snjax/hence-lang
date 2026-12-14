import FormalEVM.DSL.Semantics

namespace FormalEVM.DSL

/-- Pure entry conditions raising the default revert. -/
def Rule.isTest : Rule → Bool
  | ⟨[],.check _⟩ | ⟨[],.require _ none⟩ => true
  | _ => false

def Rule.test (c : Context) : Rule → Bool
  | ⟨[],.check e⟩ => (e.eval {c with responses := []}).isSome
  | ⟨[],.require e none⟩ => e.eval {c with responses := []} == some 1
  | _ => false

def Method.tests (m : Method) := m.body.takeWhile Rule.isTest
def Method.rest (m : Method) := m.body.dropWhile Rule.isTest
def Method.passes (m : Method) (c : Context) := m.tests.all (Rule.test c)

variable {m : Method} {c : Context} {f : Frame} {r : Rule} {rs : List Rule}

theorem Frame.stopped_fold (halted : f.stopped.isSome = true) :
    rs.foldlM (Frame.step c) f = some f := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.foldlM,Frame.step,halted,ih]

private theorem test_step (test : r.isTest = true) (c : Context) (replies : List Reply) :
    let f : Frame := {pending := replies}
    Frame.step c f r = some (if r.test c then f else f.fail) := by
  rcases r with ⟨guards,clause⟩
  cases guards with
  | cons => cases clause <;> simp [Rule.isTest] at test
  | nil =>
    cases clause with
    | check e => simp [Frame.step,enabled,Frame.apply,Rule.test]; rfl
    | require e reason =>
      cases reason with
      | some => contradiction
      | none =>
        simp [Frame.step,enabled,Frame.apply,Rule.test,Failure.fromNotice]
        cases e.eval {c with responses := []} with
        | none => rfl
        | some n => cases n with
          | zero => rfl
          | succ n => cases n <;> rfl
    | _ => contradiction

theorem Frame.tests_fold (rs : List Rule) (c : Context) (replies : List Reply) :
    let f : Frame := {pending := replies}
    rs.foldlM (Frame.step c) f =
      if (rs.takeWhile Rule.isTest).all (Rule.test c)
      then (rs.dropWhile Rule.isTest).foldlM (Frame.step c) f
      else some f.fail := by
  dsimp only
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases check : r.isTest with
    | false => simp [List.takeWhile,List.dropWhile,check]
    | true =>
      rw [List.foldlM_cons,test_step check]
      cases pass : r.test c with
      | true => simp [List.takeWhile,List.dropWhile,check,pass,ih]
      | false =>
        simp [List.takeWhile,check,pass]
        exact Frame.stopped_fold rfl

theorem Method.reject (accepted : m.toSignature.accepts c.args = true)
    (bad : m.passes c = false) :
    m.execute c [] = some {result := .failure .empty} := by
  unfold passes tests at bad
  simp [execute,accepted,Frame.tests_fold m.body c [],bad,Frame.close,Frame.fail]

theorem Method.static_reject (accepted : m.toSignature.accepts c.args = true)
    (pass : m.passes c = true) (locked : m.rest = ⟨[],.enterTransient⟩ :: rs)
    (static : c.static = true) :
    m.execute c [] = some {result := .failure .staticViolation} := by
  unfold passes tests at pass
  unfold rest at locked
  simp [execute,accepted,Frame.tests_fold m.body c [],pass,locked,List.foldlM_cons,
    Frame.step,enabled,Frame.apply,static]
  rw [Frame.stopped_fold rfl]
  rfl

end FormalEVM.DSL
