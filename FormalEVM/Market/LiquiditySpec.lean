import FormalEVM.Market.Behavior
import FormalEVM.Market.Liquidity

namespace FormalEVM.Market
open World World.Execution
set_option maxRecDepth 32000
set_option maxHeartbeats 450000

attribute [local irreducible] run continueAt IR.ServiceRoute.tag IR.Region.sig
variable {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {xs : List Nat}

private theorem liftReceipt {o : Liquidity.Origin} {target : DSL.Service.Target}
    {guard : Bool} {rel : Liquidity.Relation} {r : Option Outcome}
    (h : Liquidity.Conforms o rel r) (eq : rel = service o f target xs guard) :
    Settled o f target xs guard Liquidity.Agrees r := by
  subst rel
  cases r <;> exact h

private theorem supplyEq (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State) (g : Nat)
    (cpu : EVM.Frame) :
    Liquidity.supplyService (pool live j f s) (next (start j f) g cpu j) false =
    service (pool live j f s) f (.named "addLiquidity") (Liquidity.args true (Pure.input f))
      (liquidityGate j f s true) := rfl

private theorem redeemEq (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State) (g : Nat)
    (cpu : EVM.Frame) :
    Liquidity.redeemService (pool live j f s) (next (start j f) g cpu j) false =
    service (pool live j f s) f (.named "removeLiquidity") (Liquidity.args false (Pure.input f))
      (liquidityGate j f s false) := rfl

theorem Ready.liquidity {b : Bool} (h : Ready live j f s)
    (free : j.ledger.state.transient f.owner 0 = 0) (ask : Allowed f (.liquidity b) xs) :
    NamedResult live j f s (.liquidity b) xs := by
  have setup : Liquidity.Setup j f live s :=
    ⟨h.img,h.ordinary,h.direct,h.rep,h.valid,h.fit,h.clean⟩
  have lock : Liquidity.isLocked j f = false := by simp [Liquidity.isLocked,free]
  obtain ⟨size,ax⟩ := ask.liquidity
  rw [ax]
  cases b
  · have good := Liquidity.removeLiquidity setup ask.hit.same size
    rw [lock] at good
    unfold entered at good
    exact liftReceipt good (redeemEq live j f s _ _)
  · have good := Liquidity.addLiquidity setup ask.hit.same size
    rw [lock] at good
    unfold entered at good
    exact liftReceipt good (supplyEq live j f s _ _)

end FormalEVM.Market

