import FormalEVM.IR.Auto.ServiceTradeDecision

namespace FormalEVM.TestServiceTradeDecision
open EVM IR.Auto.ServicePriceLimits DSL.Exchange.Full
open DSL.Service (Answer Outcome Effect)
open Liquidity (transfer)

def storage : DSL.State := fun _ => 400
def earlier : List Effect := [.log "earlier" [42]]
def ok : Answer := .abi (.returned 1)
def paid : Answer := .send true []

/-- Exercise each normalized order with calldata built from its DSL arguments.
    Use two distinct selectors for each nonempty input. -/
def outcomes (o : Trade.Order) (x : Nat) (rs : List Answer) (static : Bool)
    (selector : Nat) : Option Outcome × Option Outcome :=
  let a : DSL.Ambient := ⟨200,30,3,if o.payable then 10 else 0⟩
  let t := o.trade a 100
  let data := if o.args.isEmpty then [] else write 4 selector ++ o.args.flatMap (write 32)
  let i : Input := ⟨data,a.value⟩
  let decision := (choose i x t.limit t.direction t.exact).2
  ((decision.interpret a storage 100 t.recipient i static rs earlier).map Prod.fst,
   (Trade.settle a storage 100 t static rs earlier x).map Prod.fst)

def buy : Trade.Order := .ether .output 12 50 (some 600)
def orders : List Trade.Order := .receive :: [none,some 600].flatMap fun recipient =>
  [.ether .input 10 50 recipient, .ether .output 12 50 recipient,
   .token .input 12 10 50 recipient, .token .output 12 10 50 recipient]

#guard orders.all fun order => [0x12345678,0x89abcdef].all fun selector =>
  [false,true].all fun static => [0,1,7,10,11].all fun x =>
    [[],[paid],[ok],[paid,ok],[.send false []],[.abi (.returned 0)],
     [paid,.abi (.returned 0)],[paid,ok,ok]].all fun replies =>
       let (actual,expected) := outcomes order x replies static selector
       actual == expected

-- The refund goes to the caller first. A failed refund prevents token delivery.
#guard (outcomes buy 7 [paid,ok] false 42).1 == some ⟨.success [7], earlier ++ [
  .call (.send 100 3) paid,
  .call (.abi 400 0 transfer [600,12] .abi .closed) ok,
  .log "TokenPurchase" [100,7,12]]⟩
#guard (outcomes buy 7 [.send false []] false 42).1 ==
  some ⟨.failure .empty, earlier ++ [.call (.send 100 3) (.send false [])]⟩
#guard (outcomes buy 7 [] true 42).1 == some ⟨.failure .staticViolation, earlier⟩
#guard (outcomes buy 11 [] false 42).1 == some ⟨.failure .empty, earlier⟩
#guard (outcomes buy 10 [paid,ok] false 42).1 == none
#guard (outcomes .receive 7 [ok] false 42).1.map (·.result) == some (.success [])

end FormalEVM.TestServiceTradeDecision
