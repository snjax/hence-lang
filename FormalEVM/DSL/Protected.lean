import FormalEVM.DSL.Required
import FormalEVM.World.Footprint

namespace FormalEVM.DSL.Contract

private def skips (field : String) (r : Rule) : Bool :=
  match r.clause with
  | .write e _ => decide (e ≠ .scalar field)
  | _ => true

private def gated (field : String) : List Rule → Bool
  | ⟨[], .require e _⟩ :: _ => decide (e = .eq .sender (.scalar field))
  | _ => false

/-- Sufficient check for preserving one scalar. With authorization enabled,
    writers must start with an unconditional sender check against that scalar.
    An absent method can only revert under Contract.admits. -/
def protects (contract : Contract) (field name : String) (authorized : Bool) : Bool :=
  match contract.method name with
  | none => true
  | some m => m.body.all (skips field) || (authorized && gated field m.body)

private theorem scalar_key {e : Expr} {c : Context} {field : String}
    (h : e.key c = some (.scalar field)) : e = .scalar field := by
  cases e <;> simp [Expr.key, Option.bind_eq_some_iff] at h ⊢
  exact h

private theorem skips_sound {field : String} {r : Rule} (h : skips field r = true) :
    World.Footprint.Skips (.scalar field) r := by
  obtain ⟨_, clause⟩ := r
  cases clause <;> simp [skips, World.Footprint.Skips] at h ⊢
  intro c eq
  exact h (scalar_key eq)

private theorem denied {field : String} {ctx : Context} {body : List Rule} {replies : List Reply}
    (h : gated field body = true) (away : ctx.sender ≠ ctx.read (.scalar field))
    (need : Required ctx [] replies body) : False := by
  unfold gated at h
  split at h
  · rename_i e _ _
    have eq := of_decide_eq_true h
    subst e
    simp [Required, Expr.eval, away] at need
  · contradiction

theorem protected_eq {contract : Contract} {field name : String} {ctx : Context}
    {replies : List Reply} {out : Outcome} {next : State} {authorized : Bool}
    (ok : contract.protects field name authorized = true)
    (auth : authorized = true → ctx.sender ≠ ctx.read (.scalar field))
    (step : contract.admits name ctx replies out next) :
    next (.scalar field) = ctx.read (.scalar field) := by
  obtain ⟨_, _, _, step⟩ := step
  unfold protects at ok
  cases found : contract.method name with
  | none =>
    simp only [found] at step
    exact congrFun step.2.2.symm _
  | some m =>
    simp only [found] at step ok
    obtain ⟨p, exec, _, realized⟩ := step
    rcases Bool.or_eq_true_iff.mp ok with free | guarded
    · exact World.Footprint.unchanged
        (fun r hr => skips_sound (List.all_eq_true.mp free r hr)) exec realized
    obtain ⟨yes, gate⟩ := Bool.and_eq_true_iff.mp guarded
    cases result : p.result with
    | failure =>
      simp only [Plan.realizes, result] at realized
      exact congrFun realized.symm _
    | success => exact (denied gate (auth yes) (Method.required exec result).2).elim

end FormalEVM.DSL.Contract
