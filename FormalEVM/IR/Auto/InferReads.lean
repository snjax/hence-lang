import FormalEVM.IR.Auto.FieldRead
import FormalEVM.IR.Auto.NamedStorage
import Lean.Elab.SyntheticMVars
import Lean.Meta.AppBuilder

/-! Derive public getters from the actual Fixed endpoints and the encoder.
The layout names are documentation; method names need not match them.
This is a producer only. Surface.link still checks endpoint equality, and
verify_projection compares every exposed word on a symbolic state. -/
namespace FormalEVM.IR.Auto.Surface
open DSL.Fixed Lean Meta Elab

private def elements (xs : Expr) : MetaM (Array Expr) := do
  let mut xs := xs
  let mut result := #[]
  repeat
    xs ← whnf xs
    if xs.isAppOfArity ``List.nil 1 then return result
    unless xs.isAppOfArity ``List.cons 3 do
      throwError "expected a fixed list of getters or storage words, got {xs}"
    result := result.push xs.appFn!.appArg!
    xs := xs.appArg!
  return result

private structure Getter where
  name : Expr
  kind : Expr
  get : Expr
  count : Option Nat

private def Getter.row (r : Getter) (slot : Nat) : MetaM Expr :=
  match r.count with
  | none => mkAppM ``scalar #[r.name, mkNatLit slot, r.kind, r.get]
  | some n => mkAppM ``array #[r.name, mkNatLit slot, mkNatLit n, r.kind, r.get]

private def shape (σ d : Expr) (indexed : Bool) : MetaM (Option Getter) := withNewMCtxDepth do
  let name ← mkFreshExprMVar (mkConst ``String)
  let kind ← mkFreshExprMVar (mkConst ``Atom)
  let nat := mkConst ``Nat
  let count ← mkFreshExprMVar nat
  let out ← if indexed then mkArrow nat nat else pure nat
  let get ← mkFreshExprMVar (← mkArrow σ out)
  let row ← if indexed then mkAppM ``arrayQuery #[name, count, kind, get]
            else mkAppM ``scalarQuery #[name, kind, get]
  -- Match at query level. Keep user-defined accessors as functions, since
  -- reducing them here can introduce non-executable recursors.
  let some want ← unfoldDefinition? row | return none
  unless ← withReducible (isDefEq want d) do return none
  let mut n := none
  if indexed then
    let some k ← getNatValue? (← instantiateMVars count) | return none
    n := some k
  let name ← instantiateMVars name
  let kind ← instantiateMVars kind
  let get ← instantiateMVars get
  if name.hasMVar || kind.hasMVar || get.hasMVar then return none
  return some ⟨name,kind,get,n⟩

private def position (state : Expr) (slots : Array Expr) (r : Getter) : MetaM Nat := do
  let width := r.count.getD 1
  unless 0 < width && width ≤ slots.size do
    throwError "invalid storage width {width} for getter {r.name}"
  let mut found := none
  for i in [:slots.size - width + 1] do
    let mut same := true
    for k in [:width] do
      let term := mkApp r.get state
      let term := if r.count.isSome then mkApp term (mkNatLit k) else term
      unless ← isDefEq term slots[i+k]! do
        same := false
        break
    if same then
      if found.isSome then throwError "ambiguous storage position for getter {r.name}"
      found := some i
  let some n := found | throwError "no matching storage position for getter {r.name}"
  return n

elab "infer_reads " ds:term " using " encode:term : term => do
  let encode ← Term.elabTerm encode none
  let t ← whnf (← inferType encode)
  unless t.isForall do throwError "expected a storage encoder"
  let σ := t.bindingDomain!
  let methods ← Term.elabTermEnsuringType ds (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Endpoint) σ))
  Term.synthesizeSyntheticMVarsNoPostponing
  let methods ← elements (← instantiateMVars methods)
  withLocalDeclD `state σ fun state => do
    let words ← elements (mkApp encode state)
    let mut rows := #[]
    for d in methods do
      let r ← match ← shape σ d false with
        | some r => pure r
        | none => do
          let some r ← shape σ d true | throwError "expected a scalar or indexed storage getter, got {d}"
          pure r
      rows := rows.push (← r.row (← position state words r))
    mkListLit (mkApp (mkConst ``FieldRead) σ) rows.toList

end FormalEVM.IR.Auto.Surface
