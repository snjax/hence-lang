import FormalEVM.DSL.Semantics

namespace FormalEVM.World.Footprint

open DSL

/-- A syntactic condition sufficient for a logical cell to be unchanged.
    Applied only to the local equations. This is not a proof of isolation
    from other contracts with a shared physical layout. -/
def Skips (k : Key) (r : DSL.Rule) : Prop :=
  match r.clause with
  | .write e _ => ∀ c, e.key c ≠ some k
  | _ => True

private def Free (k : Key) (f : DSL.Frame) := ∀ u ∈ f.updates, u.target ≠ k

private theorem updates {k j change ctx u} (ne : j ≠ k)
    (h : DSL.Change.update ctx j change = some u) : u.target ≠ k := by
  cases change <;> simp [Change.update] at h
  all_goals first | subst u; exact ne | obtain ⟨_,_,rfl⟩ := h; exact ne

private theorem apply {k c f a g} (old : Free k f)
    (allowed : match a with | Clause.write e _ => ∀ ctx, e.key ctx ≠ some k | _ => True)
    (step : DSL.Frame.apply f c a = some g) : Free k g := by
  cases a with
  | write e eff =>
    simp only [DSL.Frame.apply] at step
    split at step
    · cases step; exact old
    · cases hj : e.key c with
      | none => simp [hj] at step; subst g; exact old
      | some j =>
        have ne : j ≠ k := by
          intro h; subst j; exact allowed c hj
        cases hu : eff.update c j with
        | none => simp [hj, hu] at step; subst g; exact old
        | some u =>
          simp [hj, hu] at step
          subst g
          intro v mem
          exact (List.mem_append.mp mem).elim (old v)
            (fun one => List.mem_singleton.mp one ▸ updates ne hu)
  | call i =>
    simp only [DSL.Frame.apply, DSL.Frame.interact] at step
    cases h : i.target.output .address c <;> simp [h] at step
    · subst g; exact old
    cases args : wireArgs c i.method.inputs i.args <;> simp [args] at step
    · subst g; exact old
    cases pending : f.pending with
    | nil => simp [pending] at step
    | cons r rs =>
      cases r <;> simp [pending] at step
      all_goals first | subst g; exact old | split at step <;> cases step <;> exact old
  | _ =>
    simp only [DSL.Frame.apply] at step
    repeat' first | cases step; exact old | split at step

private theorem one {k c f g r} (old : Free k f) (allowed : Skips k r)
    (step : DSL.Frame.step c f r = some g) : Free k g := by
  unfold DSL.Frame.step at step
  split at step
  · cases step; exact old
  · dsimp only at step
    split at step
    · exact apply old allowed step
    all_goals cases step; exact old

private theorem fold {k c f g rs} (old : Free k f) (allowed : ∀ r ∈ rs, Skips k r)
    (steps : List.foldlM (DSL.Frame.step c) f rs = some g) : Free k g := by
  induction rs generalizing f with
  | nil => cases steps; exact old
  | cons r rest ih =>
    cases step : DSL.Frame.step c f r with
    | none => simp [step] at steps
    | some mid =>
      simp [step] at steps
      exact ih (one old (allowed r (by simp)) step) (fun a h => allowed a (by simp [h])) steps

theorem unchanged {k c m replies p contract s}
    (allowed : ∀ r ∈ m.body, Skips k r)
    (done : DSL.Method.execute m c replies = some p)
    (ok : DSL.Plan.realizes p contract c.read s) : s k = c.read k := by
  unfold DSL.Plan.realizes at ok
  split at ok
  · rw [ok]
  · apply ok.1.frame
    unfold DSL.Method.execute at done
    by_cases args : m.toSignature.accepts c.args = true
    · cases steps : m.body.foldlM (DSL.Frame.step c) {pending := replies} with
      | none => simp [args, steps] at done
      | some f =>
        simp [args, steps] at done
        obtain ⟨_, rfl⟩ := done
        exact fold (by simp [Free]) allowed steps
    · cases replies <;> simp [args] at done
      subst p; simp

end FormalEVM.World.Footprint
