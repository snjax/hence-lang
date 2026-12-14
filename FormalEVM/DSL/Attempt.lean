import FormalEVM.DSL.Required

namespace FormalEVM.DSL

/-- Decoded calls with complete reply witnesses yield a plan. No solution
    to a plan is allowed to rewrite the plan's trace or result. -/
def Contract.attempt (contract : Contract) (name : String) (c : Context)
    (rs : List Reply) : Option Plan :=
  match contract.method name with
  | none => if rs.isEmpty then some {result := .failure .empty} else none
  | some m => m.execute c rs

variable {contract : Contract} {name : String} {c : Context} {rs : List Reply}
  {out : Outcome} {next : State} {p : Plan}

theorem Contract.admits_iff_attempt (valid : contract.valid = true)
    (user : Ty.address.fits c.sender = true) (pre : contract.invariant c.read) :
    contract.admits name c rs out next ↔
    ∃ plan, contract.attempt name c rs = some plan ∧ out = plan.toOutcome ∧
      plan.realizes contract c.read next := by
  cases found : contract.method name with
  | some m => simp [admits,attempt,valid,user,pre,found]
  | none => cases rs <;> simp [admits,attempt,valid,user,pre,found,Plan.realizes]

theorem Contract.rollback (admitted : contract.admits name c rs out next)
    {why : Failure} (reverted : out.result = .failure why) :
    next = c.read ∧ out.logs = [] := by
  have h := (admits_iff_attempt admitted.1 admitted.2.1 admitted.2.2.1).mp admitted
  obtain ⟨plan,_,rfl,step⟩ := h
  simp [Plan.realizes,reverted] at step
  exact ⟨step.symm,by simp [Outcome.logs,reverted]⟩

theorem Contract.determined (admitted : contract.admits name c rs out next)
    {out' : Outcome} {next' : State} (again : contract.admits name c rs out' next') :
    out = out' := by
  obtain ⟨a,ha,rfl,_⟩ := (admits_iff_attempt admitted.1 admitted.2.1 admitted.2.2.1).mp admitted
  obtain ⟨b,hb,rfl,_⟩ := (admits_iff_attempt again.1 again.2.1 again.2.2.1).mp again
  cases Option.some.inj (ha.symm.trans hb)
  rfl

end FormalEVM.DSL
