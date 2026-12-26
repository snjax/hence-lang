import Hence.Core.Theory.Import

/-!
A field `total = ?` gets its value from an invariant such as `sum(Saver.saved) == total`. What a call does to it follows from the
entries that the call changes: the sums before and after differ exactly there. `note_sums` writes this down as an equation between
numbers, so that `omega` can use it.
-/
namespace Hence.Core.Spec

private theorem address_fits {k : Nat} (h : k < 2^160) : keysFit [Ty.address] [k] := keysFit_cons (has_below rfl h) keysFit_nil

/-- Two sums over accounts differ by the entries that differ. -/
theorem Adds.changed {F G : Nat → Nat} {n m : Nat} (a : Adds [Ty.address] (fun ks => F (ks.headD 0)) n)
    (b : Adds [Ty.address] (fun ks => G (ks.headD 0)) m) (xs : List Nat) (nd : xs.Nodup) (fits : ∀ x ∈ xs, x < 2^160)
    (same : ∀ k, k ∉ xs → G k = F k) : m + (xs.map F).sum = n + (xs.map G).sum := by
  -- No list of another length is a key, so the functions are compared only where they count.
  have b' : Adds [Ty.address] (fun ks => if keysFit [Ty.address] ks then G (ks.headD 0) else F (ks.headD 0)) m :=
    b.congr fun ks h => ite_eq_left h
  have := a.diff b' (xs.map ([·])) (List.Pairwise.map _ (fun x y ne => by simpa using ne) nd)
    (by intro k h; obtain ⟨x,m,rfl⟩ := List.mem_map.mp h; exact address_fits (fits x m)) (by
      intro ks no
      by_cases h : keysFit [Ty.address] ks
      · match ks, h with
        | [], h => simp [keysFit] at h
        | [j], h => simpa [h] using same j (by simpa using no)
        | _ :: _ :: _, h => simp [keysFit] at h
      · simp [h])
  have e : ((xs.map ([·])).map fun ks => if keysFit [Ty.address] ks then G (ks.headD 0) else F (ks.headD 0)) = xs.map G := by
    rw [List.map_map]; exact List.map_congr_left fun x m => by simp [address_fits (fits x m)]
  rw [e,List.map_map] at this
  simpa [Function.comp_def] using this.symm

theorem Adds.changed_none {F G : Nat → Nat} {n m : Nat} (a : Adds [Ty.address] (fun ks => F (ks.headD 0)) n)
    (b : Adds [Ty.address] (fun ks => G (ks.headD 0)) m) (same : ∀ k, G k = F k) : m = n := by
  simpa using a.changed b [] .nil (by simp) fun k _ => same k

theorem Adds.changed_one {F G : Nat → Nat} {n m : Nat} (a : Adds [Ty.address] (fun ks => F (ks.headD 0)) n)
    (b : Adds [Ty.address] (fun ks => G (ks.headD 0)) m) (x : Nat) (fits : x < 2^160) (same : ∀ k, ¬ k = x → G k = F k) :
    m + F x = n + G x := by
  simpa using a.changed b [x] (by simp) (by simpa using fits) fun k no => same k (by simpa using no)

theorem Adds.changed_two {F G : Nat → Nat} {n m : Nat} (a : Adds [Ty.address] (fun ks => F (ks.headD 0)) n)
    (b : Adds [Ty.address] (fun ks => G (ks.headD 0)) m) (x y : Nat) (fx : x < 2^160) (fy : y < 2^160)
    (same : ∀ k, ¬ k = x → ¬ k = y → G k = F k) : (x = y ∧ m + F x = n + G x) ∨ (¬ x = y ∧ m + (F x + F y) = n + (G x + G y)) := by
  by_cases e : x = y
  · subst e; exact .inl ⟨rfl,a.changed_one b x fx fun k h => same k h h⟩
  · have := a.changed b [x,y] (by simpa using e) (by simpa using ⟨fx,fy⟩) fun k no => by
      have ne : ¬ k = x ∧ ¬ k = y := by simpa using no
      exact same k ne.1 ne.2
    exact .inr ⟨e,by simpa using this⟩

end Hence.Core.Spec

namespace Hence.Core.Theory
open Lean Meta Elab Tactic

/-- The table and the state in `Adds [address] (fun ks => s.Table (ks.headD 0)) n`. -/
private def table? (t : Lean.Expr) : Option (Name × Lean.Expr) := do
  let #[_,.lam _ _ b _,_] := t.consumeMData.getAppArgs | none
  let .app (.app (.const f _) s) _ := b.headBeta | none
  if s.hasLooseBVars then none else some (f,s)

/-- Adds for every sum over accounts before and after a call how the two differ, for up to two entries that the call changes. The
    new values of these entries are added too. What says that the new state is the only one is forgotten, as is what `Adds` says. -/
elab "note_sums" : tactic => do
  let mut g ← getMainGoal
  let facts := (← g.getDecl).lctx.foldr (fun d ds => if d.isImplementationDetail then ds else d :: ds) []
  let sums ← g.withContext do facts.filterMapM fun d => do
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOf ``Spec.Adds then return (table? t).map fun (f,s) => (d,f,s) else return none
  for d in facts do
    let t ← instantiateMVars d.type
    -- `∀ k, b.Table k = … if k = x then … else …`
    let .forallE _ (.const ``Nat _) body _ := t | continue
    let some (_,left,right) := body.eq? | continue
    let .app (.app (.const f _) after) (.bvar 0) := left | continue
    let some (now,_,_) := sums.find? fun (_,f',s) => f' == f && s == after | continue
    let places ← IO.mkRef (#[] : Array Lean.Expr)
    right.forEach fun e => do
      if let some (_,.bvar 0,x) := e.eq? then if !x.hasLooseBVars then places.modify fun xs => if xs.contains x then xs else xs.push x
    let xs ← places.get
    for (before,f',s) in sums do
      if f' != f || s == after then continue
      let made ← g.withContext <| observing? do
        let rule ← match xs.size with
          | 0 => pure ``Spec.Adds.changed_none | 1 => pure ``Spec.Adds.changed_one | 2 => pure ``Spec.Adds.changed_two
          | _ => throwError "too many places"
        let partly ← mkAppM rule (#[before.toExpr,now.toExpr] ++ xs)
        let (more,_,_) ← forallMetaTelescope (← inferType partly)
        for m in more do
          let rest ← Tactic.run m.mvarId! do
            let d ← Term.exprToSyntax d.toExpr
            evalTactic (← `(tactic| first
              | omega
              | (intro k; simp only [$d:term]; done)
              | (intro k one; simp only [$d:term, one, ite_false, Nat.add_zero, Nat.sub_zero]; done)
              | (intro k one two; simp only [$d:term, one, two, ite_false, Nat.add_zero, Nat.sub_zero]; done)))
          unless rest.isEmpty do throwError "no"
        instantiateMVars (mkAppN partly more)
      if let some e := made then
        g := (← g.withContext do g.note `differ e (some (← instantiateMVars (← inferType e)).headBeta)).2
        for x in xs do
          -- `if x = x` is decided here, since the provers do not look into it.
          let (value,proof) ← g.withContext do
            let (r,_) ← simp (body.instantiate1 x) (← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addConst ``ite_true,← ({} : SimpTheorems).addConst ``eq_self]) (congrTheorems := ← getSimpCongrTheorems))
            return (r.expr,← mkExpectedTypeHint (← r.mkCast (mkApp d.toExpr x)) r.expr)
          g := (← g.withContext do g.note `value proof (some value)).2
  for d in facts do
    let t ← instantiateMVars d.type
    let only ← g.withContext <| forallTelescope t fun _ e => do
      let some (ty,_,_) := e.eq? | return false
      return ty.getAppFn.constName?.any (· matches .str _ "State")
    if only || (← g.withContext do whnfR t).isAppOf ``Spec.Adds then g ← g.tryClear d.fvarId
  replaceMainGoal [g]

end Hence.Core.Theory
