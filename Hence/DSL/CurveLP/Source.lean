import Lean.Elab.BuiltinTerm
import Hence.DSL.Bounded.Source
import Hence.DSL.CurveLP

namespace Hence.DSL.CurveLP

set_option maxRecDepth 96000 in
def raw : List Nat := by_elab
  return Lean.toExpr ((include_str "../../../examples/historical/CurveLP.hence").toUTF8.data.toList.map UInt8.toNat)

set_option maxRecDepth 96000 in
set_option maxHeartbeats 48000000 in
theorem translated : Bounded.Translation raw program imports := ⟨by decide +kernel⟩

end Hence.DSL.CurveLP
