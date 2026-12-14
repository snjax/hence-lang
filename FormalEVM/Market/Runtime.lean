import FormalEVM.Market.History
import FormalEVM.Market.DirectSpec
import FormalEVM.Market.RouteSpec
import FormalEVM.Market.LiquiditySpec

namespace FormalEVM.Market
open World World.Execution
open Exchange (Represents)
set_option maxRecDepth 32000
set_option maxHeartbeats 450000

/-- One rule for every invocation of the deployed image, starting at PC zero. -/
theorem runtime : Runtime := by
  intro live j f s h
  cases admission h.ordinary h.img with
  | locked busy stop => exact .locked busy stop
  | denied target xs stop => exact .denied target xs stop (h.rejects stop)
  | empty free zero routed go => exact .empty free zero routed (h.receiver free zero go)
  | allowed free x xs input =>
    refine .named free x xs input ?_
    cases x with
    | base m => exact h.base free input
    | liquidity b => exact h.liquidity free input
    | direct dir e to => exact h.trades free input
    | routed k => exact h.routed free input

variable {scope : LP.Scope} {owner : Address} {qs : List Exchange.Invocation} {last : EVM.Storage.State}

theorem lifetime (sender gas : Nat) (access : EVM.Deployment.AccessList)
    (enough : 742708 + EVM.Deployment.accessFee access ≤ gas) (sep : LP.Separate scope)
    (trace : Recorded scope owner (EVM.Deployment.initial owner.val access) qs last) :
    EVM.Deployment.run init sender owner.val 0 gas access =
      .created code (EVM.Deployment.initial owner.val access) (742708 + EVM.Deployment.accessFee access) ∧
    ∃ u, Audit scope DSL.empty qs u ∧ DSL.Exchange.Valid u ∧
      DSL.Ambient.Clean u ∧ Represents scope last u := by
  obtain ⟨created,rep,v⟩ := deploy sender owner.val access gas enough scope
  exact ⟨created,iterate runtime v DSL.Ambient.clean_empty rep sep trace⟩

end FormalEVM.Market
