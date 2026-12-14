import FormalEVM.Market.Behavior
import FormalEVM.Market.Direct.Checked

namespace FormalEVM.Market
open World World.Execution
set_option maxRecDepth 32000
set_option maxHeartbeats 450000

attribute [local irreducible] run continueAt
variable {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {xs : List Nat}

theorem Ready.trade {k : Direct.Arm} (h : Ready live j f s)
    (free : j.ledger.state.transient f.owner 0 = 0) (go : run j f = continueAt j f k.pc)
    (abi : k.width ≤ f.data.length ∧ k.clean (snapshot (start j f)) = true)
    (empty : k = .receive ↔ f.data.length = 0) :
    let order := k.order (snapshot (start j f))
    Settled (pool live j f s) f order.target order.args (directGate j f k) Direct.Agrees (run j f) := by
  let o := pool live j f s
  have checked := Direct.checked k o f h.img h.direct rfl h.rep h.valid h.fit.balance h.fit.payment abi empty
  dsimp only
  rw [go]
  apply Direct.Handles.settled checked
  intro rs out t
  have eq := Direct.admits_iff k o f h.valid h.clean h.fit.balance h.fit.payment abi rs out t
  have un : Direct.locked o f = false := by
    change decide (j.ledger.state.transient f.owner 0 ≠ 0) = false
    rw [free]
    rfl
  dsimp only at eq
  rw [un] at eq
  exact eq

theorem Ready.receiver (h : Ready live j f s) (free : j.ledger.state.transient f.owner 0 = 0)
    (zero : f.data = []) (go : run j f = continueAt j f 2198) : Received live j f s :=
  h.trade (k:=.receive) free go ⟨Nat.zero_le _,rfl⟩ (by simp [zero])

theorem Ready.trades {dir : DSL.Exchange.Direction} {e : DSL.Exchange.Exact} {to : Bool}
    (h : Ready live j f s) (free : j.ledger.state.transient f.owner 0 = 0)
    (ask : Allowed f (.direct dir e to) xs) : NamedResult live j f s (.direct dir e to) xs := by
  let k := Direct.Named.arm dir e to
  let d := snapshot (start j f)
  obtain ⟨abi,ax⟩ := ask.direct d rfl
  have nn : k ≠ .receive := by cases dir <;> simp [k,Direct.Named.arm]
  have emp : k = .receive ↔ f.data.length = 0 := by
    have long : 4 ≤ f.data.length := ask.hit.long
    exact ⟨fun h => (nn h).elim,fun _ => by omega⟩
  have ok := h.trade (k:=k) free (ask.hit.execution h.ordinary h.img) abi emp
  dsimp only at ok
  rw [Direct.Arm.target_eq d k nn,←ax] at ok
  exact ok

end FormalEVM.Market

