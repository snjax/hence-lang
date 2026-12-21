import Hence.IR.Auto.InferProduct
import Hence.DSL.UInt

namespace Hence.TestCheckedDistance
open DSL IR.Auto.ProductPlan

private def raw (x y : Nat) := Checked.mul (max x y - min x y) 7
private def exact (x y : Nat) := Checked.mul (DSL.UInt.subExact (max x y) (min x y)
  (Nat.le_trans (Nat.min_le_left ..) (Nat.le_max_left ..))) 7
private def other (x y : Nat) := Checked.mul (DSL.UInt.subExact (max x y) x (Nat.le_max_left ..)) 7

example : (infer_product exact kernels []) = (infer_product raw kernels []) := rfl

/-- error: expected the distance between two words -/
#guard_msgs in
def invalid := infer_product other kernels []

end Hence.TestCheckedDistance
