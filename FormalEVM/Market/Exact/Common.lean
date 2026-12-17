import FormalEVM.DSL.Exchange.Price
import FormalEVM.World.Gate

/-! Lightweight arithmetic and metering rules shared by replay and the
    original exchange paths. Neither the image nor its layout is fixed. -/
namespace FormalEVM.Market
namespace Exact
open World World.Execution

def low (j : State) (p : Process) (gas : Nat) (k : Option Outcome) : Option Outcome :=
  if p.env.gas < gas then some ⟨j,.exception,0,p.observations⟩ else k

variable {p q : Process} {gas : Nat} {j : State} {out : Option Outcome}

theorem adv (path : Gate.Linear p gas q) (next : eval j q = out) :
    eval j p = low j p gas out := by
  unfold low
  split
  · exact path.low (by assumption) j
  · exact (path.paid (Nat.le_of_not_lt (by assumption)) j).trans next

theorem bind {a : Option Outcome} {f g : Outcome → Option Outcome}
    (h : ∀ x, a = some x → f x = g x) : a.bind f = a.bind g := by
  cases a with
  | none => rfl
  | some x => exact h x rfl

end Exact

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
