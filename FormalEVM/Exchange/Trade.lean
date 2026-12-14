import FormalEVM.Exchange.Price
import FormalEVM.DSL.Exchange.Trade.Admits

namespace FormalEVM.Exchange.Trade
open EVM DSL.Exchange.Full DSL.Exchange.Full.Trade DSL.Exchange.Full.Liquidity Price

def reserves : DSL.Exchange.Direction → Nat → Nat → Nat × Nat
  | .ethToToken,eth,tokens => (eth,tokens)
  | .tokenToEth,eth,tokens => (tokens,eth)

theorem same (d : DSL.Exchange.Direction) (e : DSL.Exchange.Exact) (eth tokens amount : Nat) :
    DSL.Exchange.ordered d e eth tokens amount =
    DSL.Exchange.price e (reserves d eth tokens).1 (reserves d eth tokens).2 amount := by
  cases d <;> rfl

/-- Composition at the boundary immediately after a successful reserve read.
    The EVM conclusion covers the checked arithmetic subroutine. The DSL
    conclusion includes the entire service trace, even if payment fails. -/
theorem direct {a : DSL.Ambient} {s t : DSL.State} {o : DSL.Service.Outcome}
    {caller r : Nat} {order : Order} {static : Bool} {rs : List DSL.Service.Answer}
    {c : Bytes} {pc reject reply : Nat}
    (ok : a.Valid) (pre : DSL.Ambient.Clean s) (h : DSL.Exchange.Valid s)
    (sender : caller < 2^160) (valid : order.Valid) (active : order.active a = true)
    (received : r < 2^256)
    (checked : check c pc reject reply (order.trade a caller).exact = true)
    (i : Input) (m : Bytes) :
    let d := order.trade a caller
    let xy := reserves d.direction (a.balance-a.value) r
    let q := DSL.Exchange.price d.exact xy.1 xy.2 d.amount
    let tr : Trace := [.call (.abi (DSL.Exchange.token s) 0 balanceOf [a.self] .abi .closed)
      (.abi (.returned r))]
    Path c i ⟨pc,[xy.1,xy.2,d.amount],m⟩ (fee reject reply d.exact q)
      (landing reject reply m (evaluate d.exact xy.1 xy.2 d.amount) q) ∧
    (program.admits order.target a {sender := caller,args := order.args,read := s,static}
        (.abi (.returned r)::rs) o t ↔ priced a s caller d static rs tr q = some (o,t)) := by
  dsimp only
  constructor
  · have eth := Nat.lt_of_le_of_lt (Nat.sub_le a.balance a.value) ok.balance
    apply Price.run checked i m _ _ _ _ _ (Order.bounds ok sender valid).1 (Order.positive active)
    all_goals cases (order.trade a caller).direction <;> first | exact eth | exact received
  · rw [admits_iff ok pre h sender valid]
    have fit : DSL.Exchange.balanceOf.output.fits r = true := decide_eq_true received
    simp only [quote,active,ite_true,ask,fit,same,List.nil_append]
    rfl

end FormalEVM.Exchange.Trade
