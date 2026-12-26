import Hence.Core.Theory.Apart
import Hence.Core.Theory.Duties
import Hence.Core.Spec.Prove

/-!
`Sure p` from the proofs that `Prove.keeps` finds for the entries of `p`. Each of them can come from a run of its own.
-/
namespace Hence.Core.Theory
open Lean Meta Elab Term Spec

/-- Tries the duty `clear` of a method: what the requires say excludes that two keys are the same. -/
def clearDuty (clear : Name) : TermElabM Lean.Expr := do
  let said := mkIdent (clear.getPrefix ++ `clash)
  let goal := mkIdent clear
  let proof ← try Term.withoutErrToSorry do
    let t ← elabTerm (← `(by
      unfold $goal:ident; intros
      first
        | (simp_all [$said:ident]; done)
        | (simp only [$said:ident] at *; grind)
        | (simp_all [$said:ident]; omega))) (some (.const clear []))
    synthesizeSyntheticMVarsNoPostponing; instantiateMVars t
    catch _ => throwError "{clear} is not shown"
  if proof.hasSorry || proof.hasExprMVar then throwError "{clear} is not shown"
  return proof

/-- Is the method free, by computation or with the duty `clear` from `duty`? `name` is that of the method in the import. -/
private def free (x : Name) (p : Core.Spec) (e : Lean.Expr) (first : Bool) (name : Name) (m : Method) (duty : Name → TermElabM Lean.Expr) :
    TermElabM Lean.Expr := do
  if m.body.known && (m.body.scan []).isSome then
    let h ← mkEqRefl (toExpr true)
    return ← mkAppOptM ``free_clear #[e,toExpr first,toExpr m,← mkExpectedTypeHint h (← mkEq
      (← mkAppM ``Bool.and #[← mkAppM ``Body.known #[← mkAppM ``Method.body #[toExpr m]],
        ← mkAppM ``Option.isSome #[← mkAppM ``Body.scan #[toExpr ([] : Seen),← mkAppM ``Method.body #[toExpr m]]]]) (toExpr true))]
  let apart := x ++ name ++ `apart
  let some info := (← getEnv).find? apart | throwError "{name}: two updates may meet in one entry. `hence_duties` states what has to be shown"
  let clear := x ++ name ++ `clear
  let proof ← if info.type.isAppOf ``Not || !info.type.isForall || !info.type.bindingDomain!.isConstOf clear then pure (.const apart [])
    else pure (mkApp (.const apart []) (← mkExpectedTypeHint (← duty clear) (.const clear [])))
  let (closed,same) := (Lean.mkConst (x ++ `closed),Lean.mkConst (x ++ `same_view))
  let rule := if first then ``free_creation else ``free_method
  mkAppOptM rule ((#[some e,none,none] : Array (Option Lean.Expr)) ++ (if first then #[] else #[some (toExpr m)]) ++ #[some closed,some same,← mkEqRefl (toExpr true),some proof])

/-- Adds `name : Sure e` for the definition `e` with the value `p`. `proofs` has one proof for each of `Spec.entries p`, in their order.
    For methods in which two updates may meet, `duty` proves the duty `clear` of `hence_duties` for the import `x`, by itself if it can. -/
def sure (name : Name) (p : Core.Spec) (e : Lean.Expr) (proofs : Array Lean.Expr) (x : Name := .anonymous)
    (duty : Name → TermElabM Lean.Expr := clearDuty) : TermElabM Lean.Expr := do
  unless known p do throwError "{", ".intercalate ((unclear p).map fun (entry,why) => s!"{entry}: {why}")}"
  unless even p do throwError "an invariant with nondecreasing may have no value"
  unless proofs.size == (Spec.entries p).length do throwError "{proofs.size} proofs for {(Spec.entries p).length} entries"
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Sure #[e])
  let [a,creation,methods,receive,b,c,d] ← goal.mvarId!.applyConst ``sure_each | throwError "sure_each"
  let put (g : MVarId) (h : Lean.Expr) : MetaM Unit := do
    unless ← isDefEq (← g.getType) (← inferType h) do throwError "this is a proof of something else:{indentExpr (← inferType h)}"
    g.assign (← mkExpectedTypeHint h (← g.getType))
  let each (g : MVarId) (hs : Array Lean.Expr) : TermElabM Unit := do
    let mut g := g
    for h in hs do
      let [one,rest] ← g.applyConst ``Prove.all_cons | throwError "methods"
      put one h; g := rest
    for _ in ← g.applyConst ``Prove.all_nil do throwError "methods"
  let last (g : MVarId) (h : Option Lean.Expr) : TermElabM Unit := do
    match h with
    | none => for _ in ← g.applyConst ``Prove.none_nil do throwError "receive"
    | some h => for g in ← g.applyConst ``Prove.some_one do put g h
  a.assign (← mkDecideProof (← a.getType))
  put creation (← free x p e true `create p.creation duty)
  each methods (← (methodNames p.methods).toArray.mapM fun (n,m) => free x p e false n m duty)
  last receive (← p.receive.mapM fun m => free x p e false `receive m duty)
  let n := p.methods.length
  put b proofs[0]!
  each c proofs[1:n+1]
  last d proofs[n+1]?
  addDecl (.thmDecl {name, levelParams := [], type := ← mkAppM ``Sure #[e], value := ← instantiateMVars goal})
  return .const name []

end Hence.Core.Theory
