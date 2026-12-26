import Hence.Core.Exec.Tactic

/-! What a contract says about any valid state, written out once.

Every path and every reason needs the invariants and the limits of the stored words at its own state. To unfold
them there took more time than most of the arithmetic, so they are theorems about all states: `rule_1 : Valid s → …`
for an invariant, `member_1` that it is one, and `word_1 : Stored s → k < 256 → s "balance" [k] < 2^256` for a table.
`invariants` and `words` look for them by name and do without them where there are none. -/
namespace Hence.Core.Verify
open Lean Meta

/-- The function that adds the entries of `e` at some keys, its sum over all keys, and the proof as `Adds`. `holds` has
a proof of each rule in `localRules`. -/
private partial def adding (k : Known) (s : Expr) (holds : Spec.Rule → Option Expr) (keys : List Spec.Ty) : Spec.Expr → MetaM (Option Expr)
  | .read t _ => do
    let some i := k.spec.invariants.find? fun i => i.rule.whole?.any fun (t',keys',_) => t == t' && keys == keys'
      | return none
    let some (_,_,total) := i.rule.whole? | return none
    let some (_,eval) ← value s total | return none
    let some rule := holds i.rule | return none
    let whole ← mkAppM ``Spec.total_holds #[rule,eval]
    some <$> mkAppM ``Spec.Total.adds #[whole]
  | .op .add x y => do
    let (some x,some y) := (← adding k s holds keys x,← adding k s holds keys y) | return none
    some <$> mkAppM ``Spec.Adds.plus #[x,y]
  | .op .mul x y => do
    let (c,e,rule) := if x.scoped 0 then (x,y,``Spec.Adds.times) else (y,x,``Spec.Adds.times')
    let (some (c,_),some e) := (← value s c,← adding k s holds keys e) | return none
    some <$> mkAppM rule #[c,e]
  | _ => return none
where
  value (s : Expr) (e : Spec.Expr) : MetaM (Option (Expr × Expr)) := do
    let lhs ← mkAppM ``Spec.Expr.eval #[s,.const ``Spec.nobody [],← mkListLit (.const ``Nat []) [],toExpr e]
    let (r,proof) ← simpTerm lhs true lists
    let some v := r.app2? ``Option.some | return none
    return some (v.2,← mkExpectedTypeHint proof (← mkEq lhs r))

/-- What a pairing says about the two sums and any places. -/
private def compared (k : Known) (s : Expr) (holds : Spec.Rule → Option Expr) (p : Pairing) : MetaM (Option Expr) := do
  let (some a,some b) := (← adding k s holds p.keys p.left,← adding k s holds p.keys p.right) | return none
  let half := fun (h : Expr) => return (← instantiateMVars (← inferType h)).getArg! 1
  let (f,g) := (← half a,← half b)
  let each ← withLocalDeclD `ks (← mkAppM ``List #[.const ``Nat []]) fun ks => do
    let claim ← if p.zero then mkArrow (← mkEq (g.beta #[ks]) (mkNatLit 0)) (← mkEq (f.beta #[ks]) (mkNatLit 0))
      else mkAppM ``LE.le #[f.beta #[ks],g.beta #[ks]]
    mkForallFVars #[ks] (← mkArrow (← mkAppM ``Spec.keysFit #[toExpr p.keys,ks]) claim)
  let goal ← mkFreshExprSyntheticOpaqueMVar each
  let mut m := goal.mvarId!
  let mut keys := #[]
  let mut fits := #[]
  for _ in p.keys do
    let [m'] ← m.applyConst ``Spec.every_cons | return none
    let (xs,m') ← m'.introN 2 [`key,`fit]
    (keys,fits,m) := (keys.push (Expr.fvar xs[0]!),fits.push (Expr.fvar xs[1]!),m')
  let [m'] ← m.applyConst ``Spec.every_nil | return none
  m := m'
  if p.zero then m := (← m.intro `none).2
  for i in k.spec.invariants do
    let .every tys _ := i.rule | continue
    unless tys == p.keys do continue
    let some all := holds i.rule | return none
    let some m' ← m.withContext do
      let fit ← fits.foldrM (init := mkConst ``True.intro) fun h rest => mkAppM ``And.intro #[h,rest]
      let list ← natList keys.toList
      let all ← mkExpectedTypeHint all (← whnf (← inferType all))
      let one := mkApp2 all list (← mkExpectedTypeHint fit (← mkAppM ``Spec.keysFit #[toExpr p.keys,list]))
      let (short,same) ← simpTerm (← inferType one) true lists
      if short.isConstOf ``False then return none
      return some (← Core.Tactic.haveFact m `rule short (← mkEqMP same one)).2 | return none
    m := m'
  for g in ← compute m do unless ← linear g do return none
  some <$> mkAppM (if p.zero then ``Spec.Adds.none else ``Spec.Adds.pair) #[a,b,← instantiateMVars goal]

/-- The theorems, with their statements and proofs. `root` is where they go. -/
def onceForAll (k : Known) (root : Name) : MetaM (List (Name × Expr × Expr)) := do
  let k := {k with facts := .anonymous}
  let state := Expr.const ``Spec.State []
  let mut out := []
  for (i,n) in k.spec.invariants.zipIdx do
    let mem ← member k i
    out := (memberName root n,← inferType mem,mem) :: out
    let .holds _ := i.rule | continue
    let some (type,value) ← withLocalDeclD `s state fun s => do
      withLocalDeclD `valid (← mkAppM ``Core.Spec.Valid #[← k.source,s]) fun valid => do
        let (short,same) ← simpTerm (← mkAppM ``Spec.Rule.Holds #[s,toExpr i.rule]) true (lists ++ [``Spec.Rule.Holds])
        if short.isConstOf ``True || short.isConstOf ``False then return none
        let proof ← mkEqMP same (mkApp2 (← mkAppM ``And.right #[valid]) (toExpr i) mem)
        return some (← mkForallFVars #[s,valid] short,← mkLambdaFVars #[s,valid] proof) | continue
    out := (ruleName root n,type,value) :: out
  -- from the rules that it needs, so that it can also be used where only these are known, see `Known.after`
  let near := k.spec.localRules
  for (p,n) in (pairings k.spec).zipIdx do
    let some (type,value) ← withLocalDeclD `s state fun s => do
      let known ← near.mapM fun i => mkAppM ``Spec.Rule.Holds #[s,toExpr i.rule]
      withLocalDeclsD (known.toArray.map fun h => (`holds,fun _ => pure h)) fun hs => do
        let holds := fun r => ((near.map (·.rule)).zip hs.toList).lookup r
        let some proof ← observing? (compared k s holds p) <&> Option.join | return none
        let xs := #[s] ++ hs
        return some (← mkForallFVars xs (← inferType proof),← mkLambdaFVars xs proof) | continue
    out := (pairName root n,type,value) :: out
  for t in k.homes.map (·.1) ++ k.graves.map (·.name) do
    let some (n,keys) := (k.spec.tables.zipIdx.find? (·.1.name == t)).map fun (t,n) => (n,t.keys) | continue
    let keys := keys.mapIdx fun i _ => ((`k).appendIndexAfter i,fun (_ : Array Lean.Expr) => pure (mkConst ``Nat))
    let made ← withLocalDeclD `s state fun s => do
      withLocalDeclsD keys.toArray fun ks => do
        withLocalDeclD `stored (← mkAppM ``Package.Stored #[k.package,s]) fun stored => do
          let some proof ← word k stored t (← natList ks.toList) | return none
          let (short,same) ← simpTerm (← inferType proof) true (lists ++ [``Storage.Entry.Admits,``Storage.Fits,``Spec.Inside])
          if short.isConstOf ``True || short.isConstOf ``False then return none
          let xs := #[s] ++ ks ++ #[stored]
          return some (← mkForallFVars xs short,← mkLambdaFVars xs (← mkEqMP same proof))
    let some (type,value) := made | continue
    out := (wordName root n,type,value) :: out
  return out.reverse

end Hence.Core.Verify
