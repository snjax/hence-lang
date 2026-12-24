import Hence.Core.Exec.Tactic

/-! What a contract says about any valid state, written out once.

Every path and every reason needs the invariants and the limits of the stored words at its own state. To unfold
them there took more time than most of the arithmetic, so they are theorems about all states: `rule_1 : Valid s → …`
for an invariant, `member_1` that it is one, and `word_1 : Stored s → k < 256 → s "balance" [k] < 2^256` for a table.
`invariants` and `words` look for them by name and do without them where there are none. -/
namespace Hence.Core.Verify
open Lean Meta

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
  for (t,_) in k.homes do
    let some (n,keys) := (k.spec.tables.zipIdx.find? (·.1.name == t)).map fun (t,n) => (n,t.keys) | continue
    let keys := keys.mapIdx fun i _ => ((`k).appendIndexAfter i,fun (_ : Array Lean.Expr) => pure (mkConst ``Nat))
    let made ← withLocalDeclD `s state fun s => do
      withLocalDeclsD keys.toArray fun ks => do
        withLocalDeclD `stored (← mkAppM ``Package.Stored #[k.package,s]) fun stored => do
          let some proof ← word k stored t (← natList ks.toList) | return none
          let (short,same) ← simpTerm (← inferType proof) true (lists ++ [``Storage.Entry.Admits,``Storage.Fits])
          if short.isConstOf ``True || short.isConstOf ``False then return none
          let xs := #[s] ++ ks ++ #[stored]
          return some (← mkForallFVars xs short,← mkLambdaFVars xs (← mkEqMP same proof))
    let some (type,value) := made | continue
    out := (wordName root n,type,value) :: out
  return out.reverse

end Hence.Core.Verify
