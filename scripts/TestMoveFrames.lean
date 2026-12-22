import Hence.ThreePool.MoveFrames

/-! A successful prediction covers a specific ABI row. Shortening, reordering,
    underpricing or duplicating the list must fail even when all rows exist. -/
namespace Hence.Tests.MoveFrames
open ThreePool.MoveFrames
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

example : priced listed = true := by native_decide
example : listed.length = 6 := by native_decide
example : priced listed.reverse = false := by native_decide
example : priced (listed.drop 1) = false := by native_decide
example : priced (listed ++ listed.take 1) = false := by native_decide
example : listed.all (fun b => !priced (listed.map fun x =>
    if x.signature = b.signature then {x with frame := x.frame - 1} else x)) = true := by
  native_decide

end Hence.Tests.MoveFrames
