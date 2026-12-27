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
  have := a.diff b (xs.map ([·])) (List.Pairwise.map _ (fun x y ne => by simpa using ne) nd)
    (by intro k h; obtain ⟨x,m,rfl⟩ := List.mem_map.mp h; exact address_fits (fits x m)) (by
      intro ks h no
      match ks, h with
      | [], h => simp [keysFit] at h
      | [j], _ => exact same j (by simpa using no)
      | _ :: _ :: _, h => simp [keysFit] at h)
  rw [List.map_map,List.map_map] at this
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

/-- Each credit or debit contributes to the sum at one address. For debits, `check` requires enough funds
for *all* debits at that address together, including those whose keys happen to coincide. -/
private def Contributions (f : Nat → Nat) (n : Nat) (check : Nat → Prop) : Prop :=
  Adds [Ty.address] (fun ks => f (ks.headD 0)) n ∧ ∀ k, f k ≠ 0 → check k

private theorem Contributions.empty (check : Nat → Prop) : Contributions (fun _ => 0) 0 check :=
  ⟨Adds.zero _, fun _ ne => absurd rfl ne⟩

private theorem Contributions.one (check : Nat → Prop) (x n : Nat) (fits : x < 2^160) (ok : check x) :
    Contributions (fun k => if k = x then n else 0) n check := by
  constructor
  · have := Adds.of (f := fun ks => if ks.headD 0 = x then n else 0) [[x]] (by simp)
      (by simpa using address_fits fits) (by
        intro ks h nz
        match ks, h with
        | [], h => simp [keysFit] at h
        | [k], _ => simp_all
        | _ :: _ :: _, h => simp [keysFit] at h)
    simpa using this
  · intro k nz; by_cases h : k = x
    · exact h.symm ▸ ok
    · simp [h] at nz

private theorem Contributions.plus {check : Nat → Prop} {f g : Nat → Nat} {n m : Nat}
    (a : Contributions f n check) (b : Contributions g m check) :
    Contributions (fun k => f k + g k) (n+m) check :=
  ⟨a.1.plus b.1, fun k nz => by
    by_cases h : f k = 0
    · exact b.2 k (by simpa [h] using nz)
    · exact a.2 k h⟩

/-- Totals can be compared without enumerating the equality patterns among the keys.
The pointwise bound is what lets us cancel a subtraction over natural numbers. -/
private theorem Adds.settled {F G : Nat → Nat} {n m : Nat} (a : Adds [Ty.address] (fun ks => F (ks.headD 0)) n)
    (b : Adds [Ty.address] (fun ks => G (ks.headD 0)) m) {D C : Nat → Nat} {outgoing incoming : Nat}
    (d : Contributions D outgoing (fun k => D k ≤ F k)) (c : Contributions C incoming (fun _ => True))
    (update : ∀ k, G k = F k - D k + C k) : m + outgoing = n + incoming := by
  apply (b.plus d.1).unique
  refine (a.plus c.1).congr fun ks _ => ?_
  have enough : D (ks.headD 0) ≤ F (ks.headD 0) := by
    by_cases z : D (ks.headD 0) = 0
    · exact z.symm ▸ Nat.zero_le _
    · exact d.2 _ z
  rw [update]
  omega

end Hence.Core.Spec

namespace Hence.Core.Theory
open Lean Meta Elab Tactic

/-- The table and the state in `Adds [address] (fun ks => s.Table (ks.headD 0)) n`. -/
private def table? (t : Lean.Expr) : Option (Name × Lean.Expr) := do
  let #[_,.lam _ _ b _,_] := t.consumeMData.getAppArgs | none
  let .app (.app (.const f _) s) _ := b.headBeta | none
  if s.hasLooseBVars then none else some (f,s)

private def discharge (goal : Lean.Expr) : TacticM Lean.Expr := do
  let e ← mkFreshExprSyntheticOpaqueMVar goal
  let rest ← Tactic.run e.mvarId! do
    evalTactic (← `(tactic| first
      | trivial
      | (apply Spec.Ctx.Real.sender; assumption)
      | (apply Spec.Ctx.Real.self; assumption)
      | ((try simp only [eq_self, ite_true]); first | assumption | omega)))
  unless rest.isEmpty do throwError "a debit or address bound is missing"
  instantiateMVars e

/-- Sum the tree of terms `if k = x then n else 0` from the imported update. Keep each occurrence of a key. -/
private partial def contributions (check t : Lean.Expr) : TacticM Lean.Expr := do
  if t.isAppOfArity ``HAdd.hAdd 6 then
    let a ← contributions check t.appFn!.appArg!
    let b ← contributions check t.appArg!
    return ← mkAppM ``Spec.Contributions.plus #[a,b]
  if t == mkNatLit 0 then return ← mkAppM ``Spec.Contributions.empty #[check]
  let (``ite,#[_,test,_,value,zero]) := t.getAppFnArgs | throwError "single credit expected"
  let some (_,.bvar 0,key) := test.eq? | throwError "an address expected"
  if key.hasLooseBVars || value.hasLooseBVars || zero.hasLooseBVars || !(← isDefEq zero (mkNatLit 0)) then throwError "not a single credit"
  let p ← mkAppM ``Spec.Contributions.one #[check,key,value]
  let fits ← discharge (← inferType p).bindingDomain!
  let ok ← discharge (mkApp check key).headBeta
  return mkApp2 p fits ok

/-- Recognize `G k = F k - debits k + credits k` with either group optional. The final application checks
that the equation, both sums and the bounds are about exactly the same functions. -/
private def settled (before now update right : Lean.Expr) : TacticM Lean.Expr := do
  let (rest,credit) := if right.isAppOfArity ``HAdd.hAdd 6 then (right.appFn!.appArg!,right.appArg!) else (right,mkNatLit 0)
  let (base,debit) := if rest.isAppOfArity ``HSub.hSub 6 then (rest.appFn!.appArg!,rest.appArg!) else (rest,mkNatLit 0)
  let check ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    mkLambdaFVars #[k] (← mkAppM ``LE.le #[debit.instantiate1 k,base.instantiate1 k])
  let ds ← contributions check debit
  let cs ← contributions (mkLambda `k .default (mkConst ``Nat) (mkConst ``True)) credit
  mkAppM ``Spec.Adds.settled #[before,now,ds,cs,update]

/-- For a sum over accounts, record the values at up to two affected addresses when possible.
Otherwise compare all credits with all debits, without case splits. -/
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
      else if !xs.isEmpty then
        -- The direct sum also handles a key such as the caller whose address bound is in a `Ctx.Real`.
        if let some e ← g.withContext <| observing? <| settled before.toExpr now.toExpr d.toExpr right then
          g := (← g.withContext do g.note `differ e).2
  for d in facts do
    let t ← instantiateMVars d.type
    let only ← g.withContext <| forallTelescope t fun _ e => do
      let some (ty,_,_) := e.eq? | return false
      return ty.getAppFn.constName?.any (· matches .str _ "State")
    if only || (← g.withContext do whnfR t).isAppOf ``Spec.Adds then g ← g.tryClear d.fvarId
  replaceMainGoal [g]

end Hence.Core.Theory
