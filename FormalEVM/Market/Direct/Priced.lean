import FormalEVM.Market.Direct.Settle

namespace FormalEVM.Market.Direct
open World World.Execution
open Liquidity (Origin Live)
open DSL.Exchange.Full.Liquidity (Trace)
open DSL.Exchange.Full.Trade
open DSL.Exchange (Exact)
set_option maxRecDepth 25000
set_option maxHeartbeats 700000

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
    have large : 997 ≤ (y-n) * 997 := by have := h.2.1; omega
    have upper : 2^256 ≤ (2^256-1) * ((y-n)*997) :=
      Nat.le_trans (show 2^256 ≤ (2^256-1)*997 by decide) (Nat.mul_le_mul_left _ large)
    have small := (Nat.div_lt_iff_lt_mul (by omega : 0 < (y-n)*997)).mpr
      (Nat.lt_of_lt_of_le h.2.2.1 upper)
    omega
  · contradiction

variable {o : Origin} {p : Process} {tr : Trace} {m : Bytes} {d : Snapshot}
  {k : Arm} {r : Nat}

theorem Checks.priced (h : Live o p o.source) (snap : snapshot p = d)
    (cpu : p.cpu = ⟨k.reserve,k.stack d,m⟩)
    (mem : m.length = 64) (rd : EVM.read 32 m = r)
    (ok : (env d).Valid) (valid : (k.order d).Valid)
    (active : (k.order d).active (env d) = true)
    (silent : k = .receive ↔ d.input.data.length = 0) :
    Checks o p tr (fun rs =>
      priced (env d) o.source d.caller (k.trade d) false rs tr (k.result d r)) := by
  have sender : d.caller < 2^160 := by rw [←snap]; exact p.env.sender.isLt
  have path := quoted ok sender valid active mem rd
  unfold Arm.afterQuote at path
  cases value : k.result d r with
  | failure why =>
    rw [value,Price.landingAt] at path
    have cap := k.little d
    have rejected := Gate.Deny.linear (d:=63)
      (by exact (show Gate.Deny (image p) 63 by rw [h.img]; exact Guards.deny))
      (path p h.img snap cpu) rfl
      (by simp only [List.length_cons]; omega) o.entry
    unfold Checks
    rw [rejected]
    exact .rejected rfl
  | success n =>
    rw [value,Price.landingAt] at path
    have fits : n < 2^256 := by
      simp only [Arm.result,DSL.Exchange.ordered] at value
      split at value <;> exact quoteFits value
    apply Checks.advance (path p h.img snap cpu) rfl
    exact Checks.settle (k:=k) (d:=d) (n:=n) (m:=m) (h.step _ _) snap rfl mem fits ok valid silent

end FormalEVM.Market.Direct
