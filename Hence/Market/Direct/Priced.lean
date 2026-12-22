import Hence.Market.Exact.Common
import Hence.Market.Direct.Settle

namespace Hence.Market.Direct
open World World.Execution
open Liquidity (Origin Live)
open DSL.Exchange.Full.Liquidity (Trace)
open DSL.Exchange.Full.Trade
open DSL.Exchange (Exact)
set_option maxRecDepth 25000
set_option maxHeartbeats 700000

variable {o : Origin} {p : Process} {tr : Trace} {m : Bytes} {d : Snapshot}
  {k : Arm} {r : Nat}

theorem Checks.priced (h : Live o p o.source) (snap : snapshot p = d)
    (cpu : p.cpu = ⟨k.reserve,k.stack d,m⟩)
    (mem : m.length = 64) (rd : EVM.read 32 m = r)
    (ok : (env d).Valid) (valid : (k.order d).Valid)
    (active : (k.order d).active (env d) = true)
    (silent : k = .receive ↔ d.input.data.length = 0) :
    Checks o p tr (fun rs =>
      priced (env d) o.source d.caller (k.trade d) false rs tr (k.result d r) (k.order d).strict) := by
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

end Hence.Market.Direct
