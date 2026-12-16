import FormalEVM.IR.Auto.ServiceTradeGas
import FormalEVM.IR.Auto.ServiceTradePrefix
import FormalEVM.IR.Auto.ServiceTimedFunding

/-! Sufficient gas for a direct order from byte zero. The compiler proposes
    prices for each guard. Timed paths check them against the deployed code. -/
namespace FormalEVM.IR.Auto.ServiceTradeEntry
open EVM World.Execution ServiceSwapGas
open World hiding Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

def frameBudget (q : Bucket.Plan) (receiver : Nat) (hs : List ServiceReplay.Header)
    (costs : ServiceTrades.GuardCosts) (raw : List Nat) (deps : DSL.Service.Imports)
    (code : Bytes) (exit : Nat) (out : ServicePriceLimits.Targets)
    (ethPaid tokenPaid : Nat) (call : Call) (c : Limits) : Nat :=
  115 + prefixCost q receiver hs costs call +
    max 5 (budget raw deps code (GatedBucket.rejectPC q) exit out ethPaid tokenPaid
      (direction call) (side call) c)

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {q : Bucket.Plan} {receiver : Nat} {ts : ServiceReplay.Targets} {hs : List ServiceReplay.Header}
  {rs : List ServiceTrades.Route} {costs : ServiceTrades.GuardCosts}
  {query exit : Nat} {locks sites out}
  {perform gas sendEth collect ethPaid tokenPaid done reply : Nat}
  {p : DSL.Service.Program} {j : State} {f : World.Frame} {token : Address} {call : Call}

theorem frameFunded
    (exec : ServiceTrades.Execution raw deps code q ts receiver hs rs query locks)
    (timed : ServiceTrades.Priced code receiver (GatedBucket.rejectPC q) rs locks costs)
    (h : ServiceSettlement.Certificate raw deps code query (GatedBucket.rejectPC q) exit locks sites out
      perform gas sendEth collect ethPaid tokenPaid done reply)
    (src : DSL.Service.Translation raw deps p) (sel : Selected rs call f)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (asset : (project j f.owner).current 0 = token.val)
    (owner : f.codeAt = f.owner) (bound : j.ledger.balance f.owner < modulus)
    (paid : f.value ≤ j.ledger.balance f.owner) (c : Limits) :
    Funded c token (start j f)
      (frameBudget q receiver hs costs raw deps code exit out ethPaid tokenPaid call c)
      (World.Execution.run j f) := by
  have path := timedPrefix exec src sel img native asset timed
  unfold frameBudget
  apply path.fundedMax (GatedBucket.installed exec.admitted.router.checked) img native
  intro ok _
  exact continuationFunded h ((reach exec src sel img native asset).2 ok) img asset owner bound paid
    (prefixCost q receiver hs costs call) c

end FormalEVM.IR.Auto.ServiceTradeEntry
