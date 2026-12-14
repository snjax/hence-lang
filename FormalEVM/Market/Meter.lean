import FormalEVM.Market.Runtime
import FormalEVM.Market.Direct.Exact
import FormalEVM.Market.Route.Exact
import FormalEVM.Market.Liquidity.Exact

namespace FormalEVM.Market
open World World.Execution
open DSL.Exchange (factory token)
open Liquidity (routeResult addResult removeResult)
set_option maxRecDepth 32000
set_option maxHeartbeats 500000

attribute [local irreducible] run continueAt IR.ServiceRoute.tag IR.Region.sig

/-- Closed parent cost models for all 18 added selectors and the receiver.
    Each equation applies on a selector hit, even to short, locked,
    nonpayable or malformed calls. Only child frames run the interpreter. -/
structure Metered (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State)
    (v : DSL.Exchange.Valid s) : Prop where
  empty : f.data = [] → run j f = Direct.execute .receive j f
  swap : ∀ d e to, Operation.Hit (.direct d e to) (Pure.input f) →
    run j f = Direct.execute (Direct.Named.arm d e to) j f
  route : ∀ k, Operation.Hit (.routed k) (Pure.input f) →
    run j f = Route.Costed.execute k (pool live j f s) f
  add : Operation.Hit (.liquidity true) (Pure.input f) →
    run j f = routeResult j f 1501 (fun p =>
      addResult j s p ⟨factory s,v.metadata.factory⟩ ⟨token s,v.metadata.token⟩)
  remove : Operation.Hit (.liquidity false) (Pure.input f) →
    run j f = routeResult j f 1774 (fun p =>
      removeResult j s p ⟨token s,v.metadata.token⟩)

variable {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State}

theorem Ready.metered (h : Ready live j f s) : Metered live j f s h.valid := by
  let o := pool live j f s
  have setup : Liquidity.Setup j f live s :=
    ⟨h.img,h.ordinary,h.direct,h.rep,h.valid,h.fit,h.clean⟩
  have trade (k : Direct.Arm) : continueAt j f k.pc = Direct.execute k j f :=
    Direct.exact k o f h.img h.direct rfl h.rep h.valid h.fit.balance h.fit.payment
  constructor
  · intro zero
    exact (receive h.img h.ordinary zero).2.trans (trade .receive)
  · intro d e to hit
    exact (hit.execution h.ordinary h.img).trans (trade (Direct.Named.arm d e to))
  · intro k hit
    exact (hit.execution h.ordinary h.img).trans
      (Route.exactResult k o f h.img h.direct rfl h.rep h.valid h.fit.balance)
  · intro hit
    exact Liquidity.addLiquidity_exact setup hit.same
  · intro hit
    exact Liquidity.removeLiquidity_exact setup hit.same

theorem checkedFrame (h : Ready live j f s) :
    Conforms live j f s ∧ Metered live j f s h.valid := ⟨runtime h,h.metered⟩

end FormalEVM.Market

