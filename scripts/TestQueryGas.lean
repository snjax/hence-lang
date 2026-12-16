import FormalEVM.ThreePool.QueryGas

namespace TestQueryGas
open FormalEVM EVM IR IR.Auto IR.Auto.FrameProof IR.Auto.Batch.Timed
open ThreePool ThreePool.QueryGas DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

def prices := [ampChecked.map (·.val),quotesChecked.map (·.val)]
#eval prices
example : prices.all (fun bs => match bs with
  | some (x::xs) => (x::xs).all fun b => b.frame > b.body && b.body > 0
  | _ => false) = true := by native_decide

-- No branch can hide an unknown subroutine, including the reject side.
def unpriced : Query.Trace :=
  .invoke { amplifier with
    limit := none
    certified := by
      intro i m t r a h s w words inputs
      obtain ⟨g,_,ok⟩ := amplifier.certified (i:=i) (m:=m) (tail:=t) (args:=a) h s w words inputs
      exact ⟨g,.unknown,ok⟩ } 0 .word

example : (Query.Trace.branch 0 .word unpriced).limit = none := by rfl
example : (Query.Trace.branch 0 unpriced .revert).limit = none := by rfl
example : (Query.Trace.branch 0 .revert (.next .load .word)).limit = some 2123 := by rfl
example : (Query.Trace.branch 0 (.next .load .word) .revert).limit = some 2123 := by rfl

#print axioms Calls.GetterEstimate.computedRuns
#print axioms ampChecked
#print axioms quotesChecked
end TestQueryGas
