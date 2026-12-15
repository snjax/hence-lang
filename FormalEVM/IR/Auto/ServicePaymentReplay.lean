import FormalEVM.IR.Auto.ServicePaymentResult
import FormalEVM.IR.Auto.ServiceLiquidityPay
import FormalEVM.IR.Auto.ServiceDirectEth
import FormalEVM.Market.Exact.Common

/-! Walk the payment suffix of a recorded run. The next request is inferred
    from the equality, never supplied by a certificate author. The same rules
    cover single ERC20 payments, ETH then ERC20 and refunds then ERC20.
    The last continuation, including all application logs, stays as a goal. -/
namespace FormalEVM.IR.Auto.ServicePaymentResult
open World World.Execution
open DSL.Service (Answer Effect)

variable {code : Bytes} {j : State} {p : Process} {o : Outcome}
  {token to : Address} {r : Transfer.Request} {ret gas eth reject perform : Nat}
  {tail : List Nat} {k : Process → Option Outcome} {baseObs : List Observation}
  {rs : List Answer} {tr : List Effect}

theorem invoke_paid (eq : ServicePayout.invokeThen j p gas token r ret tail k = some o)
    (ok : o.exit.success = true) (shared : ServicePayout.Shared code reject perform gas)
    (h : Open code p) (fit : r.amount < 2^256)
    (prior : Payments p.env.owner baseObs rs tr p.observations p.journal.ledger.state.logs) :
    ∃ q, k q = some o ∧
    let ans : Answer := .abi (.returned 1)
    Payments p.env.owner baseObs (rs ++ [ans]) (tr ++ [.call (Market.Request.write token r) ans])
      q.observations q.journal.ledger.state.logs ∧
    (project q.journal q.env.owner).current = (project p.journal p.env.owner).current ∧
    q.env.owner = p.env.owner ∧ q.env.sender = p.env.sender ∧ q.env.value = p.env.value ∧
    q.env.data = p.env.data := by
  obtain ⟨q,step,finish⟩ := ServicePayout.invokeThen_success eq ok
  exact ⟨q,finish,transferred shared h fit prior step⟩

theorem send_paid (eq : ServicePayEth.sendThen j p to eth tail k = some o)
    (ok : o.exit.success = true) (shared : ServicePayout.Shared code reject perform gas)
    (h : Open code p)
    (prior : Payments p.env.owner baseObs rs tr p.observations p.journal.ledger.state.logs) :
    ∃ a, let q := Send.proceed (Send.finish p to eth tail a) tail
         let ans : Answer := .send true (Calls.data a.exit)
         k q = some o ∧ Open code q ∧
         (project q.journal q.env.owner).current = (project p.journal p.env.owner).current ∧
         Payments p.env.owner baseObs (rs ++ [ans])
           (tr ++ [.call (Exchange.Payment.request to eth) ans]) q.observations q.journal.ledger.state.logs := by
  obtain ⟨a,ran,paid,_,finish⟩ := ServicePayEth.sendThen_success eq ok
  exact ⟨a,finish,sent shared h prior ran paid tail⟩

macro "payment_prefix " path:ident " with " ok:ident : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only [Market.Exact.low,ServiceReceipt.tokenResult,ServiceReceipt.refundResult,
        ServicePayout.refundThen,ServiceDirectEth.outcome,ServiceDirectEth.collectThen,
        ServicePayEth.payThen,ServiceCharge.outcome,ServiceLiquidityPay.payToken] at $path:ident
     prune_failures $path with $ok))

open Lean.Parser.Tactic in
/-- Skip only local steps preserving image, owner, lock and call mode.
    The kernel checks these conversions at each CALL boundary. -/
macro "replay_payments " path:ident " with " ok:ident " using " shared:ident ", "
    h:ident ", " fit:term " giving " q:rcasesPatLo ", " finish:rcasesPatLo ", " hist:rcasesPatLo ", "
    same:ident ", " owner:rcasesPatLo ", " sender:rcasesPatLo ", " value:rcasesPatLo ", " data:rcasesPatLo : tactic =>
  `(tactic|
    (payment_prefix $path with $ok
     first
     | guard_hyp $path:ident : ServicePayout.invokeThen _ _ _ _ _ _ _ _ = some _
       obtain ⟨$q,$finish,$hist,preserved,$owner,$sender,$value,$data⟩ :=
         invoke_paid $path $ok $shared ⟨($h).img,($h).direct,($h).busy,($h).rw⟩ $fit (.nil _)
       have $same := preserved
     | obtain ⟨_,cont,start,kept,seen⟩ :=
         send_paid $path $ok $shared ⟨($h).img,($h).direct,($h).busy,($h).rw⟩ (.nil _)
       payment_prefix cont with $ok
       obtain ⟨$q,$finish,$hist,unchanged,$owner,$sender,$value,$data⟩ :=
         invoke_paid cont $ok $shared ⟨start.img,start.direct,start.busy,start.rw⟩ $fit seen
       have $same := unchanged.trans kept))

end FormalEVM.IR.Auto.ServicePaymentResult
