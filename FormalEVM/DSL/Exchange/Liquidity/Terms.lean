import FormalEVM.DSL.Exchange.Liquidity.Model
import FormalEVM.DSL.Exchange.Program

namespace FormalEVM.DSL.Exchange.Full.Liquidity.Term
open Service (Action Body Entry Answer)
open Expr

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem add_entry (a : Ambient) (c : Context) (rs : List Answer) :
    program.execute (.named "addLiquidity") a c rs =
      issuance.execute a.value {c with read := a.inject c.read} rs := rfl

theorem remove_entry (a : Ambient) (c : Context) (rs : List Answer) :
    program.execute (.named "removeLiquidity") a c rs =
      redemption.execute a.value {c with read := a.inject c.read} rs := rfl

end FormalEVM.DSL.Exchange.Full.Liquidity.Term
