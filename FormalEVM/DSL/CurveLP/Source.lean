import Lean.Elab.BuiltinTerm
import FormalEVM.DSL.Bounded.Source
import FormalEVM.DSL.CurveLP

namespace FormalEVM.DSL.CurveLP

set_option maxRecDepth 96000 in
def raw : List Nat := by_elab
  return Lean.toExpr ((include_str "../../../examples/historical/CurveLP.fem").toUTF8.data.toList.map UInt8.toNat)

set_option maxRecDepth 96000 in
set_option maxHeartbeats 48000000 in
theorem translated : Bounded.Translation raw program imports := ⟨by decide +kernel⟩

end FormalEVM.DSL.CurveLP
