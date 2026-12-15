import FormalEVM.DSL.Exchange.Route.Model
import FormalEVM.DSL.Exchange.Trade.Price

namespace FormalEVM.DSL.Exchange.Full.Route.Build
open Expr Liquidity
open Service (Action Entry Answer)
open Liquidity.Term

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem mapped (d : Order) (a : Ambient) (s : State) (caller : Nat) (static : Bool)
    (rs : List Answer) :
    program.execute (.named d.name) a {sender := caller,args := d.args,read := s,static} rs =
    (entry d).execute a.value
      {sender := caller,args := d.args,read := a.inject s,static} rs := by
  obtain ⟨market,exact,_,_,_,_,to,_⟩ := d
  cases market <;> cases exact <;> cases to <;> rfl

end FormalEVM.DSL.Exchange.Full.Route.Build
