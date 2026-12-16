import Lean.Elab.Tactic.Basic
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

/-- Keep the request constructor on both sides of the type check. Reducing
    Request.amount directly can force evaluation of a whole CALLDATALOAD
    on a symbolic frame in the kernel. -/
theorem fitTransfer {dst : Address} {n : Nat} (h : n < 2^256) :
    (Transfer.Request.transfer dst n).amount < 2^256 := h
theorem fitFrom {src dst : Address} {n : Nat} (h : n < 2^256) :
    (Transfer.Request.transferFrom src dst n).amount < 2^256 := h

macro "payment_width " h:term : term =>
  `(by first | exact fitTransfer $h | exact fitFrom $h)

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

/-- Keep the gate and caller frame for further external payments after
    transferFrom. Derive them from the same receipt as the recorded call. -/
theorem collect_paid {collect sold : Nat}
    (eq : ServiceCharge.outcome j p perform gas ret sold token tail k = some o)
    (ok : o.exit.success = true) (charge : ServiceCharge.Certificate code reject collect perform gas)
    (h : Open code p) (fit : sold < 2^256)
    (prior : Payments p.env.owner baseObs rs tr p.observations p.journal.ledger.state.logs) :
    ∃ q, k q = some o ∧ Open code q ∧
    let ans : Answer := .abi (.returned 1)
    Payments p.env.owner baseObs (rs ++ [ans])
      (tr ++ [.call (Market.Request.write token (ServiceCharge.request p sold)) ans])
      q.observations q.journal.ledger.state.logs ∧
    (project q.journal q.env.owner).current = (project p.journal p.env.owner).current ∧
    q.env.owner = p.env.owner ∧ q.env.sender = p.env.sender ∧ q.env.value = p.env.value ∧
    q.env.data = p.env.data := by
  unfold ServiceCharge.outcome ServiceCharge.finishWith at eq
  split at eq
  · exact (impossibleExit eq ok rfl).elim
  obtain ⟨q,step,finish⟩ := ServicePayout.invokeThen_success eq ok
  let start := ServiceCharge.packed p perform ret sold tail
  have initial : Open code start := h.next _ _
  obtain ⟨_,_,img,frame,busy,_⟩ := charge.returned
    (q:=ServiceCharge.ready p perform gas ret sold token tail) h.img h.direct h.busy step
  refine ⟨q,finish,⟨img,?_,busy,?_⟩,
    transferred (p := start) (r := ServiceCharge.request p sold) charge.shared initial fit prior step⟩
  · rw [frame]; exact h.direct
  · rw [frame]; exact h.rw

theorem send_paid (eq : ServicePayEth.sendThen j p to eth tail k = some o)
    (ok : o.exit.success = true) (shared : ServicePayout.Shared code reject perform gas)
    (h : Open code p)
    (prior : Payments p.env.owner baseObs rs tr p.observations p.journal.ledger.state.logs) :
    ∃ q bytes, let ans : Answer := .send true bytes
         k q = some o ∧ Open code q ∧
         q.env.owner = p.env.owner ∧ q.env.sender = p.env.sender ∧
         q.env.value = p.env.value ∧ q.env.data = p.env.data ∧
         (project q.journal q.env.owner).current = (project p.journal p.env.owner).current ∧
         Payments p.env.owner baseObs (rs ++ [ans])
           (tr ++ [.call (Exchange.Payment.request to eth) ans]) q.observations q.journal.ledger.state.logs := by
  obtain ⟨a,ran,paid,_,finish⟩ := ServicePayEth.sendThen_success eq ok
  obtain ⟨opened,keep,seen⟩ := sent shared h prior ran paid tail
  exact ⟨_,Calls.data a.exit,finish,opened,rfl,rfl,rfl,rfl,keep,seen⟩

theorem nextOwner (p : Process) (n : Nat) (f : EVM.Frame) (j : State) :
    (next p n f j).env.owner = p.env.owner := rfl
theorem nextSender (p : Process) (n : Nat) (f : EVM.Frame) (j : State) :
    (next p n f j).env.sender = p.env.sender := rfl

open Lean Elab Tactic in
/-- Select from the outer instruction. Trying unification with every
    rule unfolds the gas arithmetic in unrelated child frames. -/
elab "payment_op " h:ident " is " op:ident : tactic => withMainContext do
  let type ← instantiateMVars (← (← getFVarId h).getType)
  let some (_,lhs,_) := type.eq? | failure
  let name ← resolveGlobalConstNoOverload op
  unless lhs.consumeMData.headBeta.isAppOf name do failure

theorem passCheck {c : Prop} [Decidable c] {bad : Outcome} {k : Option Outcome}
    (eq : (if c then some bad else k) = some o) (ok : o.exit.success = true)
    (failed : bad.exit.success = false) : k = some o := by
  split at eq
  · exact (impossibleExit eq ok failed).elim
  · exact eq

macro "payment_program " path:ident : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only [Market.Exact.low,ServiceReceipt.tokenResult,ServiceReceipt.refundResult,
        ServicePayout.refundThen,ServiceDirectEth.outcome,ServiceDirectEth.collectThen,
        ServicePayEth.payThen,ServiceCharge.finishWith,ServiceCharge.outcome,ServiceLiquidityPay.payToken] at $path:ident))

macro "payment_prefix " path:ident " with " ok:ident : tactic =>
  `(tactic|
    (payment_program $path
     repeat' (payment_op $path is ite
              replace $path := passCheck $path $ok rfl)))

open Lean.Parser.Tactic in
/-- Skip only local steps preserving image, owner, lock and call mode.
    The kernel checks these conversions at each CALL boundary. -/
macro "replay_payments " path:ident " with " ok:ident " using " shared:ident ", "
    h:ident ", " fit:term " giving " q:rcasesPatLo ", " finish:rcasesPatLo ", " hist:rcasesPatLo ", "
    same:ident ", " owner:rcasesPatLo ", " sender:rcasesPatLo ", " value:rcasesPatLo ", " data:rcasesPatLo : tactic =>
  `(tactic|
    (payment_prefix $path with $ok
     first
     | payment_op $path is ServicePayout.invokeThen
       obtain ⟨$q,$finish,$hist,preserved,$owner,$sender,$value,$data⟩ :=
         invoke_paid $path $ok $shared ⟨($h).img,($h).direct,($h).busy,($h).rw⟩ (payment_width $fit) (.nil _)
       have $same := preserved
     | obtain ⟨mid,_,cont,start,who,source,amount,input,kept,seen⟩ :=
         send_paid $path $ok $shared ⟨($h).img,($h).direct,($h).busy,($h).rw⟩ (.nil _)
       rw [← who] at seen
       payment_prefix cont with $ok
       obtain ⟨$q,$finish,trace,unchanged,owned,fromAddr,eth,bytes⟩ :=
         invoke_paid cont $ok $shared ⟨start.img,start.direct,start.busy,start.rw⟩ (payment_width $fit) seen
       have $same := unchanged.trans kept
       simp only [ServiceCharge.request,ServiceCharge.packed,ServicePayout.packed,
         ServiceLiquidityPay.atTransfer,nextOwner,nextSender,who,source] at trace
       obtain ⟨$hist,$owner,$sender,$value,$data⟩ :=
         And.intro trace (And.intro (owned.trans who) (And.intro (fromAddr.trans source)
           (And.intro (eth.trans amount) (bytes.trans input))))))

end FormalEVM.IR.Auto.ServicePaymentResult
