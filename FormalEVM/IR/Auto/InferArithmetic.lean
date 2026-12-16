import FormalEVM.IR.Auto.InferMixedQueries

/-! Extract computed words without accepting view calls or foreign kernels.
    Discovery leaves plain getters and local actions to their own compilers. -/
namespace FormalEVM.IR.Auto.MixedQuery
open DSL.Fixed Lean Meta Elab

elab "infer_arithmetic " ds:term " using " enc:term : term =>
  PureQuery.discover ds enc #[] (some ``Plan) fun s state d =>
    PureQuery.withView s state d fun scope name inputs term => do
      unless inputs.all (· == "uint256") do throwError "expected unsigned arithmetic inputs"
      let (steps,result) ← collect scope term [] #[]
      unless steps.all (·.isAppOf ``Step.calc) do throwError "expected local arithmetic"
      mkAppM ``Plan.mk #[name,toExpr inputs,← mkListLit (mkConst ``Step) steps.toList,toExpr result]

end FormalEVM.IR.Auto.MixedQuery
