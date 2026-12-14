import ir.View
import ir.Images

namespace IR.Pool
set_option maxRecDepth 80000
set_option maxHeartbeats 80000000

def rows : View.Rows := rowsFrom "ir/curve.plan"
theorem assembled : rows.flatMap Prod.snd = plan.code := by rfl
theorem offsets : View.layout 0 rows = true := by decide +kernel
theorem runtime_rows : emit (rows.flatMap Prod.snd) ++ plan.data = runtime := by
  rw [assembled]
  exact runtime_emitted

-- Every compressed error edge lands at the same empty revert.
def checkEdge : Atom → Bool
  | .checked _ h l => h == 74 && l == 225
  | _ => true
theorem errorTargets : plan.code.all checkEdge = true ∧
    emit (View.findRow rows 19169) = [91,95,95,253] := by
  constructor
  · decide +kernel
  · rfl
end IR.Pool
