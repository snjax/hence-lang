import FormalEVM.DSL.Fixed.Bounds
import FormalEVM.DSL.ThreePool.Math

/-! Width summaries for interpolation without a concrete pool or a storage layout. -/
namespace FormalEVM.ThreePool.Words
open DSL DSL.Fixed DSL.ThreePool.Math
set_option maxHeartbeats 1600000

theorem divide {x y z} : Optional InWord (mulDiv x y z) := by
  unfold mulDiv
  derive_bounds [] <;> assumption

theorem amp {a b i j t} (aok : InWord a) (bok : InWord b)
    (endok : InWord j) (nowok : InWord t) : Optional InWord (ramp a b i j t) := by
  unfold ramp
  derive_bounds [] <;> assumption

end FormalEVM.ThreePool.Words
