import Hence.ThreePool.MoveGas

namespace TestMoveGas
open Hence IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed ThreePool DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

-- No per-method schedule is supplied. The longest branch has one
-- balance read and one optional outgoing transfer per coin.
example : Calls.MoveTree.levels withdrawBody = 7 := by decide +kernel
example : Calls.moveTreeEstimate withdrawBody = some 152966 := by decide +kernel
example : Calls.MoveTree.price 6 withdrawBody = none := by decide +kernel

#eval MoveGas.checked.map (·.val)
example : MoveGas.checked.map (·.val) =
    some [⟨"withdraw_admin_fees()",152966,153289⟩] := by decide +kernel

example : tradeBodies.map Calls.MoveTree.levels = [5] := by native_decide
example : tradeBodies.map (Calls.MoveTree.price 4) = [none] := by native_decide
example : MoveGas.tradeChecked.map (·.val) =
    some [⟨"exchange(int128,int128,uint256,uint256)",426813,427147⟩] := by native_decide

#print axioms MoveGas.tradeChecked
#print axioms MoveGas.checked
#print axioms Calls.MoveEstimate.runs
end TestMoveGas
