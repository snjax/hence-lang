import FormalEVM.Exchange.Observation
import FormalEVM.IR.Auto.ServiceRevert
import FormalEVM.IR.Auto.ServiceAttempt
import FormalEVM.IR.Auto.ServiceLiquidityLogs
import FormalEVM.IR.Auto.ServiceTradeResult

/-! Invert a payment program from a completed REVERT. Share the CALL
    boundaries and successful prefixes with replay_payments. Receipt costs
    must permit a REVERT and every launched child must be accounted for. -/
namespace FormalEVM.IR.Auto.ServicePaymentResult
open World World.Execution ServiceAttempt
open DSL.Service (Answer Effect)
set_option maxRecDepth 16000

variable {code : EVM.Bytes} {j : State} {p : Process} {o : Outcome} {bs : EVM.Bytes}
  {token to : Address} {r : Transfer.Request} {ret gas eth reject perform : Nat}
  {tail : List Nat} {k : Process → Option Outcome}

/-- Either a refused ETH payment (including balance and depth checks) or
    the same continuation state and observation prefix as in send_paid. -/
theorem sendRevert (eq : ServicePayEth.sendThen j p to eth tail k = some o)
    (stop : o.exit = .reverted bs) (shared : ServicePayout.Shared code reject perform gas)
    (h : Open code p) :
    (bs = [] ∧ ∃ bytes, Last p.env.owner p.observations (Exchange.Payment.request to eth)
        (.send false bytes) o.observed) ∨
    (∃ q bytes, let ans : Answer := .send true bytes
         k q = some o ∧ Open code q ∧
         q.env.owner = p.env.owner ∧ q.env.sender = p.env.sender ∧
         Payments p.env.owner p.observations [ans]
           [.call (Exchange.Payment.request to eth) ans] q.observations q.journal.ledger.state.logs) := by
  unfold ServicePayEth.sendThen at eq
  follow_revert eq with stop
  split at eq
  · obtain ⟨empty,_,seen,_⟩ := Revert.rejected (p:=Send.declined p to eth tail) (n:=21) eq stop
    rw [seen]
    exact .inl ⟨empty,[],.declined⟩
  follow_revert eq with stop
  rename_i a ran
  split at eq
  next ok =>
    dsimp only at eq
    follow_revert eq with stop
    obtain ⟨opened,_,seen⟩ := sent shared h (.nil _) ran ok tail
    exact .inr ⟨_,_,eq,opened,rfl,rfl,seen⟩
  next bad =>
    obtain ⟨empty,_,seen,_⟩ := Revert.rejected (p:=Send.finish p to eth tail a) (n:=21) eq stop
    rw [seen]
    have safe := (shared.sendLocked h.img h.direct h.busy to eth).2 a ran
    refine .inl ⟨empty,Calls.data a.exit,?_⟩
    rw [← Bool.eq_false_iff.mpr bad]
    exact .child rfl rfl h.rw (Market.Request.payment p to eth).1 ran safe

/-- The final token operation only accepts a true ABI word. Its success
    continuation must terminate with RETURN or an exception. -/
theorem transferRevert (eq : ServicePayout.invokeThen j p gas token r ret tail k = some o)
    (stop : o.exit = .reverted bs) (shared : ServicePayout.Shared code reject perform gas)
    (h : Open code p) (fit : r.amount < 2^256)
    (finish : ∀ q, k q = some o → False) :
    bs = [] ∧ ∃ reply, reply ≠ DSL.Reply.returned 1 ∧
      Last p.env.owner p.observations (Market.Request.write token r) (.abi reply) o.observed := by
  obtain ⟨_,fail | ⟨_,_,_,next⟩⟩ := ServicePayout.reverted eq stop
  · obtain ⟨ex,fin,launched,bad,denied⟩ := fail
    obtain ⟨empty,_,seen,_⟩ := Revert.rejected denied stop
    rw [seen]
    let q := ServicePayout.ready p gas token r (ret::tail)
    have no : Wire.decode .bool ex ≠ .value 1 ∧
        ServiceCharge.Observed q token r ex fin launched := by
      cases bad with
      | depth deep => exact ⟨by decide,rfl,rfl⟩
      | child depth ran failed =>
        have locked := (shared.transferLocked (p:=q) h.img h.direct h.busy ran (ret::tail)).1
        exact ⟨failed,_,ran,rfl,Market.Request.transfer q token fit,locked,rfl⟩
    refine ⟨empty,(Wire.decode .bool ex).reply,?_,?_⟩
    · intro ack
      exact no.1 (by cases e : Wire.decode .bool ex <;> rw [e] at ack <;> cases ack <;> rfl)
    · have last := Last.transfer no.2 (pool:=p.env.owner) rfl h.rw
      simp only [decode,Market.Request.write] at last
      rw [show r.signature.output = .bool by cases r <;> rfl] at last
      exact last
  exact (finish _ next).elim

open DSL.Exchange.Full
open ServiceSettlement (Model)

def Reverted (p : Process) (o : Outcome) (bs : EVM.Bytes) (s : DSL.State) (model : Model) :=
  bs = [] ∧ ∃ rs tr, Suffix p.env.owner p.observations rs tr o.observed ∧
    ∀ extra prior, model (rs ++ extra) prior = Liquidity.stop s extra (prior ++ tr)

open Lean.Parser.Tactic in
macro "failed_transfer " path:ident " with " stop:ident " using " shared:ident ", "
    h:ident ", " fit:term " giving " empty:rcasesPatLo ", " reply:rcasesPatLo ", " bad:rcasesPatLo ", " hist:rcasesPatLo : tactic =>
  `(tactic|
    (obtain ⟨$empty,$reply,$bad,$hist⟩ :=
       transferRevert $path $stop $shared ⟨($h).img,($h).direct,($h).busy,($h).rw⟩ (payment_width $fit)
         (by intro q finish
             simp only [ServiceCompletion.tokenResult,ServiceDirectEth.receipt,
               ServiceLiquidityLogs.issueResult,ServiceLiquidityPay.receipt] at finish
             exact Revert.final finish $stop)))

/-- Choose the first terminal denial from the checked payment operations.
    A successful send prefixes the next failure. A successful last transfer
    cannot yield a completed REVERT. -/
macro "revert_payments " path:ident " with " stop:ident " using " shared:ident ", "
    h:ident ", " fit:term ", " asset:ident : tactic =>
  `(tactic|
    (payment_program $path
     follow_revert $path with $stop
     first
     | payment_op $path is ServicePayout.invokeThen
       failed_transfer $path with $stop using $shared, $h, $fit giving empty, reply, bad, last
       have hist : Suffix _ _ _ _ _ := last.suffix
     | payment_op $path is ServicePayEth.sendThen
       rcases sendRevert $path $stop $shared ⟨($h).img,($h).direct,($h).busy,($h).rw⟩ with
          ⟨empty,_,last⟩ | ⟨q,_,cont,start,who,sender,paid⟩
       all_goals first
       | have hist : Suffix _ _ _ _ _ := last.suffix
       | payment_program cont
         follow_revert cont with $stop
         failed_transfer cont with $stop using $shared, start, $fit giving empty, reply, bad, last
         rw [←who] at paid
         have hist : Suffix _ _ _ _ _ := last.after paid
         simp only [ServiceCharge.request,ServiceCharge.packed,ServicePayout.packed,ServiceLiquidityPay.atTransfer,
                    nextOwner,nextSender,who,sender] at hist
     all_goals
       simp (config := {failIfUnchanged := false}) only [ServiceCharge.request,ServiceCharge.packed,ServicePayout.packed,
         ServicePayEth.atCall, ServiceLiquidityPay.atTransfer, nextOwner,nextSender,
         ServiceSettlement.obs_next,ServiceSettlement.value_next,ServiceSettlement.data_next] at hist
       refine ⟨empty,_,_,hist,?_⟩
       intro extra prior
       simp only [ServiceSettlement.interpret, ServicePriceLimits.Decision.interpret,
         Trade.sellETH,Trade.sellToken,Trade.pay,Liquidity.collect,Liquidity.refund,
         Liquidity.send,Bool.false_eq_true,↓reduceIte,Bool.false_and,($asset),
         List.append_assoc,List.nil_append,List.cons_append]
       first
       | rfl
       | cases reply <;> simp only [Liquidity.ask,List.append_assoc,List.nil_append,List.cons_append] <;> try rfl
         rename_i n
         have no : n ≠ 1 := fun e => bad (congrArg DSL.Reply.returned e)
         simp only [ite_eq_right no,ite_self]
         rfl))

end FormalEVM.IR.Auto.ServicePaymentResult

namespace FormalEVM.IR.Auto.ServiceSettlement
open EVM World.Execution ServicePriceLimits ServicePaymentResult
open World hiding Bytes
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
variable {code : Bytes} {raw : List Nat} {deps : DSL.Service.Imports}
  {j : State} {p : Process} {o : Outcome} {bs : Bytes} {s : DSL.State}
  {token to : Address} {reject perform gas sendEth collect ethPaid tokenPaid x cost : Nat}
  {out : Targets} {d : Decision}

theorem settle_reverted (shared : ServicePayout.Shared code reject perform gas)
    (h : Open code p) (asset : DSL.Exchange.token s = token.val)
    (fit : d.valid (Pure.input p.env))
    (eq : settle raw deps code reject out perform gas sendEth collect ethPaid tokenPaid
      j p token to x cost d = some o) (stop : o.exit = .reverted bs) :
    Reverted p o bs s (interpret (snapshot p) to s d) := by
  cases d <;> simp only [settle, Decision.valid] at eq fit
  · obtain ⟨empty,_,seen,_⟩ := Revert.rejected eq stop
    refine ⟨empty,[],[],?_,?_⟩
    · intro rs tr reads
      rw [seen,List.append_nil,List.append_nil]
      exact .reads reads
    · intro rs tr
      rw [List.append_nil]; rfl
  case' refund => have fit : read 32 (p.env.data.drop 4) < modulus := EVM.read_lt 32 _
  all_goals revert_payments eq with stop using shared, h, fit, asset

end FormalEVM.IR.Auto.ServiceSettlement

namespace FormalEVM.IR.Auto.ServiceLPResult
open World World.Execution ServicePaymentResult
open DSL.Exchange.Full.Liquidity (collect refund)
set_option maxRecDepth 18000

variable {code : EVM.Bytes} {raw : List Nat} {deps : DSL.Service.Imports}
  {j : State} {p : Process} {o : Outcome} {bs : EVM.Bytes} {s : DSL.State} {token : Address}
  {reject perform gas issued removed tokens minted eth : Nat} {tail : List Nat}

theorem issue_reverted (shared : ServicePayout.Shared code reject perform gas)
    (h : Open code p) (asset : DSL.Exchange.token s = token.val) (fit : tokens < EVM.modulus)
    (eq : ServiceCharge.outcome j p perform gas issued tokens token tail
      (ServiceLiquidityLogs.issueResult raw deps code issued tokens minted j) = some o)
    (stop : o.exit = .reverted bs) :
    Reverted p o bs s (collect (Exchange.ambient p.journal p.env) s p.env.sender.val tokens minted false) := by
  revert_payments eq with stop using shared, h, fit, asset

theorem redeem_reverted (shared : ServicePayout.Shared code reject perform gas)
    (h : Open code p) (asset : DSL.Exchange.token s = token.val) (fit : tokens < EVM.modulus)
    (eq : ServicePayEth.sendThen j p p.env.sender eth (eth::tokens::tail)
      (ServiceLiquidityPay.payToken raw deps code perform gas removed eth tokens tail j token) = some o)
    (stop : o.exit = .reverted bs) :
    Reverted p o bs s (refund s p.env.sender.val (EVM.read 32 (p.env.data.drop 4)) eth tokens false) := by
  revert_payments eq with stop using shared, h, fit, asset

end FormalEVM.IR.Auto.ServiceLPResult
