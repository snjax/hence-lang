import FormalEVM.DSL.Service.Semantics

namespace FormalEVM.DSL.Service

/-- A transient lock is tested before dispatch. The first attempted lock
    write is a separate boundary, after the entry's pure checks and before
    the first observable action. A static frame cannot acquire the lock. -/
def Program.guardedAdmits (p : Program) (locked takesGuard : Bool)
    (target : Target) (a : Ambient) (c : Context) (rs : List Answer) (o : Outcome)
    (t : State) : Prop :=
  if locked then rs = [] ∧ o = ⟨.failure .empty,[]⟩ ∧ t = c.read
  else if takesGuard && c.static then rs = [] ∧ o = ⟨.failure .staticViolation,[]⟩ ∧ t = c.read
  else p.admits target a c rs o t

variable {p : Program} {target : Target} {a : Ambient} {c : Context}
  {rs : List Answer} {o : Outcome} {t : State} {takesGuard : Bool}

theorem Program.locked :
    p.guardedAdmits true takesGuard target a c rs o t ↔
      rs = [] ∧ o = ⟨.failure .empty,[]⟩ ∧ t = c.read := Iff.rfl

theorem Program.staticGuard (ro : c.static = true) :
    p.guardedAdmits false true target a c rs o t ↔
      rs = [] ∧ o = ⟨.failure .staticViolation,[]⟩ ∧ t = c.read := by
  simp [guardedAdmits,ro]

theorem Program.available (ok : takesGuard = false ∨ c.static = false) :
    p.guardedAdmits false takesGuard target a c rs o t ↔
      p.admits target a c rs o t := by
  rcases ok with ok | ok <;> simp [guardedAdmits,ok]

end FormalEVM.DSL.Service
