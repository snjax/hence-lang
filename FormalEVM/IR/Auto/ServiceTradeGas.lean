import FormalEVM.IR.Auto.ServiceSwapGas
import FormalEVM.IR.Auto.ServiceTradeEntry

/-! The order type fixes the price path. Neither balances nor values of
    calldata words are needed to price the continuation at acquire. -/
namespace FormalEVM.IR.Auto.ServiceTradeEntry
open EVM World.Execution ServiceSwapGas
open World hiding Bytes
open DSL.Exchange (Direction Exact)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

def direction : Call → Direction
  | none => .ethToToken
  | some r => if r.ether then .ethToToken else .tokenToEth

def side : Call → Exact
  | none => .input
  | some r => r.exact

theorem branch (call : Call) (d : Snapshot) :
    (trade call d).direction = direction call ∧ (trade call d).exact = side call := by
  cases call with
  | none => exact ⟨rfl,rfl⟩
  | some r =>
    cases h : r.ether <;> cases k : r.exact <;>
      simp [trade,order,DSL.Exchange.Full.Trade.Order.trade,direction,side,h,k]

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {query reject exit : Nat} {locks sites out}
  {perform gas sendEth collect ethPaid tokenPaid done reply : Nat}
  {p : DSL.Service.Program} {j : State} {f : World.Frame} {token : Address} {call : Call}

theorem continuationFunded
    (h : ServiceSettlement.Certificate raw deps code query reject exit locks sites out
      perform gas sendEth collect ethPaid tokenPaid done reply)
    (args : Arguments p call (snapshot (start j f)))
    (img : j.ledger.code f.codeAt = code) (asset : (project j f.owner).current 0 = token.val)
    (owner : f.codeAt = f.owner) (bound : j.ledger.balance f.owner < modulus)
    (paid : f.value ≤ j.ledger.balance f.owner) (fee : Nat) (c : Limits) :
    let b := entry j f locks call fee
    Funded c token b (budget raw deps code reject exit out ethPaid tokenPaid
      (direction call) (side call) c) (eval j b) := by
  intro b
  let d := snapshot (start j f)
  let t := trade call d
  let to : World.Address := ⟨t.recipient % 2^160, Nat.mod_lt _ (by decide)⟩
  have addr : to.val = t.recipient := Nat.mod_eq_of_lt args.recipient
  have cpu : b.cpu = ⟨(locks t.direction t.exact).acquire,stack call d,[]⟩ := rfl
  rw [← stack_restore call d] at cpu
  rw [←(branch call d).1,←(branch call d).2]
  exact h.funded (p := b) (token := token) (to := to) t.direction t.exact t.limit img owner cpu
    (by rw [addr]; exact stack_restore call d) asset bound paid args.free args.pricePositive j c

end FormalEVM.IR.Auto.ServiceTradeEntry
