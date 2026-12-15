import FormalEVM.DSL.Exchange.Trade.Model
import FormalEVM.DSL.Exchange.Liquidity.Terms

namespace FormalEVM.DSL.Exchange.Full.Trade.Build
open Expr
open Service (Action Entry Body Answer)
open Liquidity
open Liquidity.Term

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem mapped (order : Order) (a : Ambient) (s : State) (caller : Nat) (static : Bool)
    (rs : List Answer) :
    program.execute order.target a {sender := caller,args := order.args,read := s,static} rs =
    (entry order).execute a.value
      {sender := caller,args := order.args,read := a.inject s,static} rs := by
  cases order with
  | receive =>
    simp only [entry,Entry.execute,Order.args,Order.payable,types,List.length_nil,
      beq_self_eq_true,List.zip_nil_left,List.all_nil,Bool.or_true,Bool.and_true,ite_true]
    rfl
  | ether e _ _ to | token e _ _ _ to => cases e <;> cases to <;> rfl

end FormalEVM.DSL.Exchange.Full.Trade.Build
