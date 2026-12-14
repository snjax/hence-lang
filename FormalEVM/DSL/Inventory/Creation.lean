import FormalEVM.DSL.Inventory.Balance

namespace FormalEVM.DSL.Inventory

private def writes (ps : List (String × Nat)) :=
  ps.map fun p => Update.assign (.scalar p.1) p.2

private theorem setAll (ps : List (String × Nat)) (sender : Nat) (f : Frame)
    (active : f.stopped = none) :
    (ps.map assign).foldlM (Frame.step {sender}) f =
      some {f with updates := f.updates ++ writes ps} := by
  induction ps generalizing f with
  | nil => simp [writes]
  | cons p ps ih =>
    simp only [List.map_cons, List.foldlM_cons]
    have one : Frame.step {sender} f (assign p) =
        some {f with updates := f.updates ++ [.assign (.scalar p.1) p.2]} := by
      simp [assign, Frame.step, active, enabled, Frame.apply, Expr.key, Expr.eval, Change.update]
    rw [one]
    simp [ih {f with updates := f.updates ++ [.assign (.scalar p.1) p.2]} active, writes]

private theorem assign_only (ps : List (String × Nat)) (k : Key) :
    (equation k (writes ps)).minus = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (equation k (.assign (.scalar p.1) p.2 :: writes ps)).minus = 0
    simp [equation]
    split <;> exact ih

private theorem funded (ps : List (String × Nat)) : underfunded empty (writes ps) = false := by
  simp only [underfunded, List.any_eq_false]
  intro u _
  simp only [Equation.underfunded, assign_only]
  split <;> simp

private theorem create (d : Scheme) (creator : Nat) :
    d.contract.initializer.execute {sender := creator} [] =
    some {result := .success 0, updates := writes d.initial} := by
  unfold Method.execute
  have start := setAll d.initial creator {} rfl
  change (d.contract.initializer.body.foldlM (Frame.step {sender := creator}) {}) = _ at start
  simp only [show d.contract.initializer.toSignature.accepts [] = true by rfl, Bool.not_true,
    Bool.false_eq_true, ite_false]
  rw [start]
  simp [Frame.close, funded, Contract.initializer, Method.outputValue, Expr.output, Expr.eval, Ty.fits]

private theorem solution {ps : List (String × Nat)} (distinct : (ps.map Prod.fst).Nodup) :
    Equations (writes ps) empty (initialState ps) := by
  intro k
  induction ps with
  | nil => simp [equation, writes, Equation.holds, initialState]
  | cons p ps ih =>
    obtain ⟨x,n⟩ := p
    rw [List.map_cons, List.nodup_cons] at distinct
    change (equation k (.assign (.scalar x) n :: writes ps)).holds _ _
    by_cases key : k = .scalar x
    · subst k
      have absent : ∀ u ∈ writes ps, u.target ≠ .scalar x := by
        intro u hu
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
        intro eq
        exact distinct.1 (List.mem_map.mpr ⟨p,hp,Key.scalar.inj eq⟩)
      simp [equation, equation_untouched absent, Update.target, Equation.holds, initialState]
    · simp [equation, Update.target, Ne.symm key, initialState, key, ih distinct.2]

theorem initializes {d : Scheme} {caller : Nat} {out : Outcome} {t : State}
    (ok : d.Valid) (sender : caller < 2^160) :
    d.contract.initializes caller [] out t ↔ out = {result := .success 0} ∧ t = init d := by
  have sol : Equations (writes d.initial) empty (init d) := solution ok.initKeys
  have only : Equations (writes d.initial) empty t ↔ t = init d :=
    ⟨fun eq => funext fun _ => eq.agree sol (by simp [writes]), fun e => e.symm ▸ sol⟩
  simp [Contract.initializes, ok.typed, Ty.fits, sender, create, Plan.realizes, only, good_iff]
  exact fun _ e => e.symm ▸ initial_good d

end FormalEVM.DSL.Inventory
