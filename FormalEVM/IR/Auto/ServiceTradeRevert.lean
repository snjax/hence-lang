import FormalEVM.IR.Auto.ServicePaymentRevert
import FormalEVM.IR.Auto.ServiceTradeRefusal

/-! Recover completed refusals without an external reply premise. The
    reserve operation is continuation-polymorphic. Pricing is driven by the
    same accepted input and the same limit policy as the success path. -/
namespace FormalEVM.IR.Auto
open World World.Execution Market
open ServiceReserveHistory
open ServiceReserve (atQuery)
open DSL.Exchange.Full
set_option maxRecDepth 18000
set_option maxHeartbeats 400000

variable {code : EVM.Bytes} {j : State} {b : Process} {token : Address}
  {pc reject head : Nat} {site : ServiceReserve.Site} {xs : List Nat}
  {k : StaticWord.Continuation} {o : Outcome} {bs : EVM.Bytes}

/-- Capture the failed decode or the exact point where the next
    continuation runs. Declines and launched children have distinct traces. -/
theorem ServiceQuoteResult.readReserve_reverted (checked : ServiceReserve.Checked code pc reject site)
    (img : image b = code) (owner : b.journal.ledger.code b.env.owner = code)
    (asset : (project b.journal b.env.owner).current 0 = token.val)
    (before : b.observations = [])
    (eq : readReserve j b token pc site head xs k = some o) (stop : o.exit = .reverted bs) :
    b.env.readOnly = false ∧
      ((bs = [] ∧ ∃ ex, PeerCall.result ex = none ∧ ServiceAttempt.Trace b.env.owner
          [ServiceReserveHistory.answer ex] [ServiceReserveHistory.event b.env.owner token ex] o.observed) ∨
        ∃ q n, Answer code b token pc site head xs q n ∧ k q n = some o) := by
  have original := eq
  unfold readReserve Market.Exact.query at eq
  dsimp only at eq
  obtain ⟨static,eq⟩ := Revert.low eq stop
  obtain ⟨acquire,eq⟩ := Revert.low eq stop
  obtain ⟨prepare,eq⟩ := Revert.low eq stop
  obtain ⟨access,eq⟩ := Revert.low eq stop
  have write := Bool.eq_false_iff.mpr static
  refine ⟨write,?_⟩
  split at eq
  · obtain ⟨empty,_,seen,_⟩ := Revert.rejected eq stop
    refine .inl ⟨empty,.refused,rfl,?_⟩
    change o.observed = b.observations at seen
    rw [seen,before]
    exact .stop .nil (.nil []) (.declined (req:=Request.read token b.env.owner))
  next depth =>
    follow_revert eq with stop
    rename_i a ran
    cases result : PeerCall.result a.exit with
    | none =>
      simp only [result,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at eq
      let q := atQuery b pc site head xs
      have gate : Gate.Installed (q.journal.ledger.code q.env.owner) reject := by
        change Gate.Installed (b.journal.ledger.code b.env.owner) _
        rw [owner]; exact checked.gate
      exact .inl ⟨(Revert.rejected eq stop).1,_,result,.reads
        (rejected_reads (q:=q) ran gate (Gate.acquired b) before eq)⟩
    | some n =>
      obtain ⟨ans,resume⟩ := ServicePriceDenial.answered (b:=b) (query:=pc)
        (s:=site) (head:=head) (xs:=xs) img asset write (Nat.le_of_not_lt acquire)
        (Nat.le_of_not_lt prepare) (Nat.le_of_not_lt access) (Nat.le_of_not_lt depth) ran result j k
      have path := resume.symm.trans original
      follow_revert path with stop
      exact .inr ⟨_,_,ans,path⟩

namespace ServiceTradeRefusal
open ServiceTradeEntry ServicePriceLimits

variable {limits : Targets} {prog : DSL.Service.Program} {call : ServiceTradeEntry.Call}
  {raw : List Nat} {deps : DSL.Service.Imports} {to : Address} {st : DSL.State}
  {exit resume perform gas sendEth collect ethPaid tokenPaid : Nat}

/-- Replay the precise source rejection, including all consumed answers,
    through the same continuation as in the successful execution. -/
theorem Source.reverted (src : Source limits prog call (snapshot b))
    (checked : ServiceReserve.Checked code pc reject site)
    (img : image b = code) (owner : b.journal.ledger.code b.env.owner = code)
    (asset : (project b.journal b.env.owner).current 0 = token.val)
    (before : b.observations = []) (direct : b.env.codeAt = b.env.owner)
    (dst : to.val = (trade call (snapshot b)).recipient)
    (shared : ServicePayout.Shared code reject perform gas)
    (coin : DSL.Exchange.token st = token.val) (clean : DSL.Ambient.Clean st)
    (valid : DSL.Exchange.Valid st)
    (path : let t := trade call (snapshot b)
            ServiceQuoteResult.outcome j b token pc reject exit site resume
              t.direction t.exact head xs
              (ServiceSettlement.outcome raw deps code reject limits perform gas sendEth collect
                ethPaid tokenPaid j token to t.direction t.exact t.limit) = some o)
    (stop : o.exit = .reverted bs) :
    b.env.readOnly = false ∧ bs = [] ∧ ∃ rs tr, ServiceAttempt.Trace b.env.owner rs tr o.observed ∧
      ∀ suffix out t, prog.admits (target call) (ambient (snapshot b))
        (ServiceTradeHistory.context call (snapshot b) st) (rs ++ suffix) out t ↔
        suffix = [] ∧ out = ⟨.failure .empty,tr⟩ ∧ t = st := by
  obtain ⟨rw,⟨empty,ex,bad,trace⟩ | ⟨q,n,ans,next⟩⟩ :=
    ServiceQuoteResult.readReserve_reverted checked img owner asset before path stop
  · exact ⟨rw,empty,_,_,trace,src.failedReply bad st coin clean valid⟩
  obtain ⟨logs,obs,reads⟩ := ans.reads checked owner
  have firstRead : ServiceRouteSource.Reads b.env.owner [.abi (.returned n)]
      [effect b.env.owner token n] q.observations := by
    rw [obs,before,List.nil_append,←List.append_nil logs]
    exact reads .nil
  refine ⟨rw,?_⟩
  unfold ServiceQuoteResult.priced at next
  cases price : ServiceQuoteResult.quote (snapshot b) (trade call (snapshot b)).direction
      (trade call (snapshot b)).exact n with
  | failure why =>
    simp only [price] at next
    obtain ⟨empty,_,seen,_⟩ := Revert.rejected next stop
    rw [seen]
    exact ⟨empty,_,_,.reads firstRead,src.failedPrice ans.history.fit price st coin clean valid⟩
  | success x =>
    simp only [price] at next
    obtain ⟨paid,endEq⟩ := Revert.low next stop
    have ready := ans.advance (resume := resume) price (Nat.le_of_not_lt paid)
    let t := trade call (snapshot b)
    let q' := ServiceQuoteResult.advance q resume
      (ServicePriceInputs.charge reject exit t.direction t.exact (.success x)) x head xs
    have opened : ServicePaymentResult.Open code q' := ⟨ready.img, by
      change (ServiceQuoteResult.advance _ _ _ _ _ _).env.codeAt = _
      rw [ready.frame]; exact direct,ready.busy,ready.rw⟩
    have pay : ServicePaymentResult.Reverted q' o bs st (ServiceSettlement.pricedModel limits call (snapshot b) n st) := by
      rw [ServiceSettlement.pricedModel_eq src.agree dst price]
      have paid' := ServiceSettlement.settle_reverted shared opened coin
        (validChoice (Pure.input q'.env) x t.limit t.direction t.exact ready.fit
          (limits.strict (Pure.input q'.env) t.direction t.exact)) endEq stop
      change ServicePaymentResult.Reverted _ _ _ _ (ServiceSettlement.interpret (snapshot q') to st
        (choose (snapshot q').input x t.limit t.direction t.exact
          (limits.strict (snapshot q').input t.direction t.exact)).2) at paid'
      rw [ready.snap] at paid'
      exact paid'
    obtain ⟨empty,rs,tr,suffix,sem⟩ := pay
    have who : q'.env.owner = b.env.owner := by rw [ready.frame]
    rw [who] at suffix
    refine ⟨empty,_,_,suffix firstRead,?_⟩
    intro extra out ending
    rw [src.reduced.admits src.verified src.shape src.args src.valid src.sender clean valid]
    have fits : Liquidity.balanceOf.output.fits n = true := decide_eq_true ans.history.fit
    simp only [ServiceTradeHistory.model,List.cons_append,List.nil_append,
      Liquidity.ask,coin,fits,↓reduceIte]
    change ServiceSettlement.pricedModel limits call (snapshot b) n st (rs ++ extra) [effect b.env.owner token n] = _ ↔ _
    rw [sem extra [effect b.env.owner token n]]
    cases extra <;> simp [Liquidity.stop,eq_comm]

end ServiceTradeRefusal
end FormalEVM.IR.Auto
