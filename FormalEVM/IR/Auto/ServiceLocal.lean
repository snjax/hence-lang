import FormalEVM.DSL.Service.Include

/-! A local inherited method consumes no external answers, even on a
    failing path. Its full relation depends only on the selected base. -/
namespace FormalEVM.DSL.Service
open DSL

def noCalls (m : Method) : Bool :=
  m.body.all fun r => !(r.clause matches .call _)

private theorem pending {c : Context} {f g : Frame} {xs : List Rule}
    (localBody : xs.all (fun r => !(r.clause matches .call _)) = true)
    (steps : xs.foldlM (Frame.step c) f = some g) : g.pending = f.pending := by
  induction xs generalizing f with
  | nil => cases steps; rfl
  | cons r xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at localBody
    obtain ⟨head,tail⟩ := localBody
    rw [List.foldlM_cons,Option.bind_eq_bind] at steps
    obtain ⟨u,step,rest⟩ := Option.bind_eq_some_iff.mp steps
    rw [ih tail rest]
    rcases r with ⟨guards,clause⟩
    simp only [Frame.step] at step
    split at step
    · cases step; rfl
    split at step
    · cases clause <;> first
        | contradiction
        | simp only [Frame.apply] at step
          repeat' first | (cases step; rfl) | split at step
    all_goals cases step; rfl

variable {p q : Program} {m : Method} {a : Ambient} {c : Context}
  {answers : List Answer} {out : Outcome} {t : State}

theorem Program.localAnswers (found : p.base.contract.method m.name = some m)
    (zero : a.value = 0) (localBody : noCalls m = true)
    (admit : p.admits (.named m.name) a c answers out t) : answers = [] := by
  obtain ⟨_,_,_,_,_,_,_,run,_⟩ := admit
  simp only [execute,found,zero,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    Option.bind_eq_bind] at run
  obtain ⟨rs,map,exec⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨plan,exec,_⟩ := Option.bind_eq_some_iff.mp exec
  have empty : rs = [] := by
    unfold Method.execute at exec
    split at exec
    · cases rs <;> first | rfl | contradiction
    obtain ⟨g,steps,endRun⟩ := Option.bind_eq_some_iff.mp exec
    refine (pending localBody steps).symm.trans ?_
    cases e : g.pending <;> first | rfl | simp [e] at endRun
  subst rs
  cases answers with
  | nil => rfl
  | cons r rs =>
    cases r <;> cases tail : rs.mapM Answer.reply <;> simp [List.mapM_cons,Answer.reply,tail] at map

theorem Program.sameInherited (valid : p.valid = true) (other : q.valid = true)
    (base : p.base.contract = q.base.contract)
    (found : q.base.contract.method m.name = some m) :
    p.admits (.named m.name) a c answers out t ↔ q.admits (.named m.name) a c answers out t := by
  simp only [Program.admits,Program.execute,valid,other,base,found]

end FormalEVM.DSL.Service
