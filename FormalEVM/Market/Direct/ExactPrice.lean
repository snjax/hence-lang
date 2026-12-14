import FormalEVM.Market.Direct.ExactLimits
import FormalEVM.Market.Direct.Reserve
import FormalEVM.Market.Exact.Read

namespace FormalEVM.Market.Direct.Meter
open World World.Execution
open Liquidity (Origin Live)
set_option maxRecDepth 40000
set_option maxHeartbeats 650000

/-- The reserve comes from the returned ABI word. The arithmetic subroutine
    charges its own branch-dependent cost even when the quote is rejected. -/
def priced (j : State) (token : Address) (d : Snapshot) (k : Arm) (p : Process) :=
  let m := p.cpu.memory
  let r := EVM.read 32 m
  let fee := k.quoteFee d r
  match k.result d r with
  | .failure _ => Gate.rejected j p (fee+5)
  | .success n =>
    let q := next p fee ⟨k.price,n::k.stack d,m⟩ p.journal
    Exact.low j p fee (settle j token d k n (recipient d k) q)

variable {o : Origin} {p : Process} {m : Bytes} {d : Snapshot} {k : Arm}

theorem price (h : Live o p o.source) (snap : snapshot p = d)
    (cpu : p.cpu = ⟨k.reserve,k.stack d,m⟩)
    (mem : m.length = 64) (ok : (env d).Valid) (valid : (k.order d).Valid)
    (active : (k.order d).active (env d) = true) :
    eval o.entry p = priced o.entry (asset o.source h.valid) d k p := by
  have sender : d.caller < 2^160 := by rw [←snap]; exact p.env.sender.isLt
  have path := quoted ok sender valid active mem (r:=EVM.read 32 m) rfl
  unfold Arm.afterQuote at path
  unfold priced
  rw [show p.cpu.memory = m by rw [cpu]]
  dsimp only
  cases value : k.result d (EVM.read 32 m) with
  | failure why =>
    rw [value,Price.landingAt] at path
    have cap := k.little d
    exact Gate.Deny.linear (d:=63)
      (by exact (show Gate.Deny (image p) 63 by rw [h.img]; exact Guards.deny))
      (path p h.img snap cpu) rfl
      (by simp only [List.length_cons]; omega) o.entry
  | success n =>
    rw [value,Price.landingAt] at path
    have fits : n < 2^256 := by
      simp only [Arm.result,DSL.Exchange.ordered] at value
      split at value <;> exact quoteFits value
    apply Exact.adv (path p h.img snap cpu)
    exact settled (k:=k) (d:=d) (n:=n) (m:=m) (h.step _ _) snap rfl mem fits ok valid

theorem query (h : Live o p o.source) (snap : snapshot p = d)
    (cpu : p.cpu = k.query d)
    (ok : (env d).Valid) (valid : (k.order d).Valid)
    (active : (k.order d).active (env d) = true) :
    let token := asset o.source h.valid
    Query.invoke o.entry p token (k.top d) k.reserve (k.rest d) =
      Exact.query o.entry p token (k.top d) k.reserve (k.rest d) (priced o.entry token d k) := by
  let token := asset o.source h.valid
  refine Exact.read o.entry p token (k.top d) k.reserve (k.rest d) _ ?_
  intro a n ran got
  let q := Query.back p token (k.top d) k.reserve (k.rest d) a
  have after := Query.preserved ran got (k.top d) k.reserve (k.rest d)
  obtain ⟨live,same⟩ := stillLive h after
  have pos : q.cpu = ⟨k.reserve,k.stack d,q.cpu.memory⟩ := by
    rw [k.stack_eq d,←after.pc,←after.stack]
  have len := after.size (by rw [cpu]; exact (by decide : ([] : Bytes).length ≤ 64))
  exact price (k:=k) live (same.trans snap) pos len ok valid active

end FormalEVM.Market.Direct.Meter
