import FormalEVM.IR.Auto.Coverage
import Lean.Meta.AppBuilder
import Lean.Elab.Term

namespace FormalEVM.IR.Auto.Coverage
open Lean Meta Elab Term FrameProof

/-- Turn a verified getter suffix into the same index representation as actions. -/
def suffixIndices {α : Type} (xs : List α) (start : Nat) :=
  List.range' start (xs.length - start)

private def indicesOf (rows : Expr) : TermElabM Expr := do
  if rows.isAppOfArity ``pick 3 then return rows.appArg!
  if rows.isAppOfArity ``List.drop 3 then
    return ← mkAppM ``suffixIndices #[rows.appArg!, rows.appFn!.appArg!]
  throwError "expected a pick of method indices or a getter suffix, got {rows}"

/-- This exporter only proposes hints. The kernel checks the original
certificates against the assembled predicates and the exact permutation. -/
private def groupOf (cert : Expr) : TermElabM Expr := do
  let t ← whnf (← inferType cert)
  unless t.isForall && t.bindingBody!.isForall do
    throwError "expected a certificate universally quantified over a group of methods"
  let binder := t.bindingBody!
  let mem := binder.bindingDomain!.consumeMData
  unless mem.isAppOf ``Membership.mem do throwError "expected a source method membership"
  let indices ← indicesOf mem.appFn!.appArg!.consumeMData
  let b := binder.bindingBody!.consumeMData
  let args := b.getAppArgs
  let some σ := args[0]? | throwError "unknown entry certificate"
  let bounds := fun (ready : Expr) => do
    unless ready.isAppOfArity ``Eventful.Ready 3 do throwError "expected word and storage bounds"
    pure ready.appFn!.appArg!
  let mode ← if b.isAppOfArity ``Surface.View 5 && b.appArg!.isAppOf ``Surface.Represents then
      pure (mkApp2 (mkConst ``Mode.getter) σ b.appArg!.appArg!)
    else if b.isAppOfArity ``Query.Linked 6 then
      pure (mkApp3 (mkConst ``Mode.query) σ (← bounds args[3]!) args[4]!)
    else if b.isAppOfArity ``FrameProof.Linked 5 then pure (mkApp (mkConst ``Mode.write) σ)
    else if b.isAppOfArity ``Eventful.Linked 7 then pure (mkApp2 (mkConst ``Mode.emit) σ args[2]!)
    else if b.isAppOfArity ``WidthGuard.LinkedHeader 6 then
      pure (mkApp2 (mkConst ``Mode.acknowledged) σ (← bounds args[3]!))
    else if b.isAppOfArity ``WidthGuard.Linked 6 then
      if args[3]!.isAppOfArity ``Eventful.Ready 3 then
        pure (mkApp2 (mkConst ``Mode.guarded) σ (← bounds args[3]!))
      else pure (mkApp (mkConst ``Mode.narrow) σ)
    else if b.isAppOfArity ``Remote.Linked 6 then
      pure (mkApp2 (mkConst ``Mode.remote) σ (← bounds args[3]!))
    else if b.isAppOfArity ``Remote.Sequence.Linked 6 then
      pure (mkApp2 (mkConst ``Mode.sequence) σ (← bounds args[3]!))
    else throwError "unsupported entry certificate {b.getAppFn}"
  let group := mkApp3 (mkConst ``Group.mk) σ indices mode
  if group.hasLooseBVars then throwError "entry conditions depend on the method binder"
  return group

elab "groups_for" "[" ps:term,* "]" : term => do
  let mut gs := #[]
  for p in ps.getElems do
    gs := gs.push (← withRef p do groupOf (← elabTerm p none))
  let some g := gs[0]? | throwError "expected a nonempty list of certificates"
  mkListLit (← inferType g) gs.toList

macro "certify_entries " groups:ident "," proof:ident " for " σ:term " using "
    "(" code:term "," plan:term "," layout:term "," events:term "," methods:term "," router:term ")"
    " from " "[" ps:term,* "]" : command => do
  let mut proofs ← `(term| trivial)
  for p in ps.getElems.reverse do
    proofs ← `(term| ⟨$p, $proofs⟩)
  `(section
      def $groups : List (Group $σ) := groups_for [$ps,*]
      theorem $proof : Complete $code $plan $layout $events $methods $groups :=
        verify $router (by decide +kernel) $proofs
    end)

end FormalEVM.IR.Auto.Coverage
