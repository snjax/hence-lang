import FormalEVM.DSL.Exchange.Price
import FormalEVM.Market.Exact.Meter

namespace FormalEVM.Market
namespace Direct
open DSL.Exchange (Exact)

/-- Exact-output quotes add one after division. Bound the denominator
    separately instead of assuming that adding one always fits. -/
theorem quoteFits {e : Exact} {x y n r : Nat}
    (ok : DSL.Exchange.price e x y n = .success r) : r < 2^256 := by
  cases e <;> simp only [DSL.Exchange.price] at ok <;> split at ok
  · rename_i h
    cases ok
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h.2.2.1
  · contradiction
  · rename_i h
    cases ok
    have large : swapNet ≤ (y-n) * swapNet := by have := h.2.1; omega
    have upper : 2^256 ≤ (2^256-1) * ((y-n)*swapNet) :=
      Nat.le_trans (show 2^256 ≤ (2^256-1)*swapNet by decide) (Nat.mul_le_mul_left _ large)
    have small := (Nat.div_lt_iff_lt_mul (by omega : 0 < (y-n)*swapNet)).mpr
      (Nat.lt_of_lt_of_le h.2.2.1 upper)
    omega
  · contradiction

end Direct
end FormalEVM.Market
