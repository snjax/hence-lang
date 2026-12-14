import FormalEVM.Market.Behavior
import FormalEVM.Market.Route.Checked

namespace FormalEVM.Market
open World World.Execution
set_option maxRecDepth 32000
set_option maxHeartbeats 450000

attribute [local irreducible] run continueAt
variable {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {xs : List Nat}

theorem Ready.routed {k : Route.Kind} (h : Ready live j f s)
    (free : j.ledger.state.transient f.owner 0 = 0) (ask : Allowed f (.routed k) xs) :
    NamedResult live j f s (.routed k) xs := by
  let o := pool live j f s
  have checked := Route.checked k o f h.img h.direct rfl h.rep h.valid h.fit.balance
  change Settled o f (.named k.endpoint.name) xs (routeGate j f k) Route.Agrees (run j f)
  rw [ask.routed.2,ask.hit.execution h.ordinary h.img]
  apply Route.Handles.settled checked
  intro rs out t
  have eq := Route.admits_iff k o f h.valid h.clean h.fit.balance h.fit.payment ask.routed.1 rs out t
  have un : Route.locked o f = false := by
    change decide (j.ledger.state.transient f.owner 0 ≠ 0) = false
    rw [free]
    rfl
  dsimp only at eq
  rw [un] at eq
  exact eq

end FormalEVM.Market

