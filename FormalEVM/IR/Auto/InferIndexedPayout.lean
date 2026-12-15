import FormalEVM.IR.Auto.InferIndexedPair
import FormalEVM.IR.Auto.InferPayout

/-! Infer the update following a shared computation on the very same
symbolic input. Use fresh names for both results so even equal constants
in two lanes cannot disguise a change to the source of a payment. -/
namespace FormalEVM.IR.Auto.IndexedPayout
open Lean Meta Elab

structure Plan where
  shared : IndexedPair.Plan
  tails : List Payout.Plan

private def continuation (shared : Expr) (k : IndexedPair.Continuation) : MetaM Expr :=
  withLocalDeclsD (#[`left,`right].map fun n => (n,fun _ => pure (mkConst ``Nat))) fun words => do
    let result ← mkAppM ``Prod.mk words
    let body := mkApp k.resume result
    let env : Payout.Env := ⟨k.ctx,k.encode,k.method,k.args,k.slots,words,#[]⟩
    let tails ← (Array.range k.bound).mapM fun i =>
      Payout.walk env (body.replaceFVar k.index (mkNatLit i))
    mkAppM ``Plan.mk #[shared,← mkListLit (mkConst ``Payout.Plan) tails.toList]

elab "infer_indexed_payout " ds:term " selecting " indices:term " using " enc:term
    " kernels " "[" names:ident,* "]" : term => do
  let heads ← names.getElems.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  IndexedPair.withPair ds indices enc heads continuation

elab "infer_indexed_payout " ds:term " using " enc:term
    " kernels " "[" names:ident,* "]" : term => do
  let heads ← names.getElems.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  IndexedPair.locatePair ds enc heads continuation

end FormalEVM.IR.Auto.IndexedPayout
