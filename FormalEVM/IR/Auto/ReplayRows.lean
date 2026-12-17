import Lean.Elab.Tactic.Basic
import FormalEVM.IR.Auto.ActionTable
import FormalEVM.IR.Auto.Inference

namespace FormalEVM.IR.Auto.FrameProof
open DSL.Fixed

open Lean Elab Meta Tactic in
elab "replay_complete" : tactic => do
  let goals ← getUnsolvedGoals
  if let first :: _ := goals then
    throwError "{goals.length} unresolved obligations, first goal:{indentD (.ofGoal first)}"

/- Iterate over the selected endpoints without backtracking through the proof
of an earlier row. A failed proof must expose its method and residual goal.
The kernel still checks addWrite for every pair and the empty tail. -/
open Lean Elab Meta Tactic in
elab "replay_each_endpoint " body:tacticSeq : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``obligations 5 do
    throwError "expected endpoint replay obligations"
  let methods ← Inference.elements goal.appFn!.appArg!
  withoutRecover <| focus do
    for d in methods, i in [:methods.size] do
      try
        evalTactic (← `(tactic| apply addWrite))
        focus do
          evalTactic body
          evalTactic (← `(tactic| replay_complete))
      catch ex =>
        let name ← whnf (← mkAppM ``Header.name #[← mkAppM ``Endpoint.header #[d]])
        throwError "replay failed for method {name} (row {i+1}):{indentD ex.toMessageData}"
    evalTactic (← `(tactic| exact True.intro))

end FormalEVM.IR.Auto.FrameProof
