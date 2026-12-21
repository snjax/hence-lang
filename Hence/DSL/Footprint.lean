import Hence.DSL.Semantics

namespace Hence.DSL.Footprint


/-- A syntactic condition sufficient for a logical cell to be unchanged.
    Applied only to the local equations. This is not a proof of isolation
    from other contracts with a shared physical layout. -/
def Skips (k : Key) (r : DSL.Rule) : Prop :=
  match r.clause with
  | .write e _ => ∀ c, e.key c ≠ some k
  | _ => True

/-- Transfer a predicate on every possible source update to the executed plan.
    A skipped rule or a failed expression contributes no new update. -/
def Allows (P : Update → Prop) : Clause → Prop
  | .write e change => ∀ c j u, e.key c = some j → change.update c j = some u → P u
  | _ => True

private def Free (P : Update → Prop) (f : DSL.Frame) := ∀ u ∈ f.updates, P u

private theorem updates {k j change ctx u} (ne : j ≠ k)
    (h : DSL.Change.update ctx j change = some u) : u.target ≠ k := by
  cases change <;> simp [Change.update] at h
  all_goals first | subst u; exact ne | obtain ⟨_,_,rfl⟩ := h; exact ne

private theorem apply {P c f a g} (old : Free P f)
    (allowed : Allows P a)
    (step : DSL.Frame.apply f c a = some g) : Free P g := by
  cases a with
  | write e eff =>
    simp only [DSL.Frame.apply] at step
    split at step
    · cases step; exact old
    · cases hj : e.key c with
      | none => simp [hj] at step; subst g; exact old
      | some j =>
        cases hu : eff.update c j with
        | none => simp [hj, hu] at step; subst g; exact old
        | some u =>
          simp [hj, hu] at step
          subst g
          intro v mem
          exact (List.mem_append.mp mem).elim (old v)
            (fun one => List.mem_singleton.mp one ▸ allowed c j u hj hu)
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

private theorem one {P c f g r} (old : Free P f) (allowed : Allows P r.clause)
    (step : DSL.Frame.step c f r = some g) : Free P g := by
  unfold DSL.Frame.step at step
  split at step
  · cases step; exact old
  · dsimp only at step
    split at step
    · exact apply old allowed step
    all_goals cases step; exact old

private theorem fold {P c f g rs} (old : Free P f) (allowed : ∀ r ∈ rs, Allows P r.clause)
    (steps : List.foldlM (DSL.Frame.step c) f rs = some g) : Free P g := by
  induction rs generalizing f with
  | nil => cases steps; exact old
  | cons r rest ih =>
    cases step : DSL.Frame.step c f r with
    | none => simp [step] at steps
    | some mid =>
      simp [step] at steps
      exact ih (one old (allowed r (by simp)) step) (fun a h => allowed a (by simp [h])) steps

theorem allUpdates {P c m replies p}
    (allowed : ∀ r ∈ m.body, Allows P r.clause)
    (done : DSL.Method.execute m c replies = some p) : ∀ u ∈ p.updates, P u := by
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

theorem unchanged {k c m replies p contract s}
    (allowed : ∀ r ∈ m.body, Skips k r)
    (done : DSL.Method.execute m c replies = some p)
    (ok : DSL.Plan.realizes p contract c.read s) : s k = c.read k := by
  unfold DSL.Plan.realizes at ok
  split at ok
  · rw [ok]
  · apply ok.1.frame
    apply allUpdates (P := fun u => u.target ≠ k) _ done
    intro r mem
    have skip := allowed r mem
    unfold Skips at skip
    cases eq : r.clause <;> rw [eq] at skip <;> try exact True.intro
    intro ctx j u key h
    exact updates (fun e => skip ctx (e ▸ key)) h

end Hence.DSL.Footprint
