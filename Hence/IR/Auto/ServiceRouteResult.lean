import Hence.IR.Auto.ServiceCallWordResult
import Hence.IR.Auto.ServiceRouteSettlement
import Hence.IR.Auto.ServiceTradeResult

/-! Invert the successful guard, collection and peer settlement in one
    recorded run. The limits belong to the lifted hop. The transfer and
    paid ABI request are interpreted by Route.forward for any prior reads. -/
namespace Hence.IR.Auto.ServiceRouteSettlement
open EVM World.Execution ServiceReplay ServicePaymentResult
open World hiding Bytes
open DSL.Exchange (Exact)
open DSL.Exchange.Full
open ServiceSettlement (Model Delivered)
open ServiceRoutes (Hop Settlements)
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

def forward (d : Snapshot) (peer to : Address) (s : DSL.State) (e : Exact) (x n : Nat) : Model :=
  let sold := if e == .input then arg d 0 else x
  let tokens := if e == .input then arg d 1 else arg d 0
  Route.forward (ServiceTradeEntry.ambient d) s d.caller peer.val e sold (value e x n)
    tokens (arg d 3) to.val false

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {reject collect perform gas tokenPaid paid done reply peerInput peerOutput : Nat}
  {j : State} {p : Process} {token peer to : Address} {o : Outcome}
  {s : DSL.State} {x n fee : Nat} {sites : Settlements} {r : Hop}

theorem resume_success {ok : Bool} {dst : EVM.Frame} {k : Process → Option Outcome}
    (eq : CheckedPath.resume j p ok dst fee k = some o) (success : o.exit.success = true) :
    ok = true ∧ k (next p fee dst p.journal) = some o := by
  unfold CheckedPath.resume at eq
  split at eq
  · exact ⟨by assumption,passCheck eq success rfl⟩
  exact (impossibleRejection eq success).elim

attribute [local irreducible] ServiceCompletion.event Gate.finalResult ServiceEmit.block
  ServiceCompletion.settled ServiceCharge.outcome ServicePeerCompletion.receipt CallWord.invoke

/-- The saved return PC, peer site and caller's stack may be relocated.
    Nothing about the peer is assumed beyond the observed word. -/
theorem forward_success {e : Exact} {site : ServicePeerPayment.Site} {tail : List Nat}
    (charge : ServiceCharge.Certificate code reject collect perform gas)
    (logs : ServiceCompletion.Certificate raw deps code tokenPaid paid done reply)
    (h : Open code p) (asset : DSL.Exchange.token s = token.val) (fit : x < 2^256)
    (eq : ServiceCharge.outcome j p perform gas site.collected (ServiceCharge.amount p (mode e x))
      token tail (fun b => ServicePeerCompletion.outcome j b site code paid
        (ServiceCompletion.event raw deps "EthPurchase") (mode e x) (value e x n) peer to) = some o)
    (ok : o.exit.success = true) :
    Delivered raw deps p o s (forward (snapshot p) peer to s e x n) := by
  have sold : ServiceCharge.amount p (mode e x) < 2^256 := by
    cases e
    · exact EVM.read_lt 32 _
    · exact fit
  obtain ⟨b,cont,opened,prior,kept,who,fromAddr,_,input⟩ :=
    collect_paid eq ok charge h sold (.nil _)
  unfold ServicePeerCompletion.outcome at cont
  dsimp only at cont
  replace cont := passCheck cont ok rfl
  rw [← who] at prior
  let how := mode e x
  let eth := value e x n
  obtain ⟨q,y,finish,_,hist,same,owner,sender,_,data,word⟩ :=
    ServiceCallWordResult.invoke_paid cont ok charge.shared.gate (opened.next _ _)
      (how.request b eth peer to) (ServicePeerPayment.request b site how eth peer to)
      (ServiceCallWordResult.peerWord how b eth peer to) (by
        simp only [Market.Peer.Mode.data, Market.Peer.first, List.append_assoc, ServicePaymentResult.tag]
        cases mode e x <;> simp only [Market.Peer.Mode.selector, Transfer.Request.id] <;> decide) prior
  simp only [ServicePeerPayment.ready,nextOwner,nextSender,ServiceSettlement.data_next,
    ServiceSettlement.journal_next] at hist same owner sender data
  rw [who] at hist
  have events := logs.actual
  simp only [ServiceCompletion.check,ServiceCompletion.ethBlock,Bool.and_eq_true] at events
  unfold ServicePeerCompletion.receipt at finish
  refine ServiceSettlement.close (p:=p) (q:=q) finish ok events.1.2.1.1.1
    (same.trans kept) (owner.trans who) (sender.trans fromAddr) hist
    (ServiceSettlement.wordsEth _) ?_
  intro before
  have valid : (Route.swap e).output.fits y = true := decide_eq_true word
  simp only [forward,Route.forward,Liquidity.ask,Route.payABI,Trade.accept,asset,valid,
    Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_assoc,List.nil_append,
    List.cons_append,List.isEmpty]
  cases e <;> simp only [how,mode,ServiceCharge.amount,Market.Peer.Mode.request,
    Market.Peer.Mode.args,Market.Peer.word,Pure.input,data,input] <;> rfl

theorem settle_success (charge : ServiceCharge.Certificate code reject collect perform gas)
    (logs : ServiceCompletion.Certificate raw deps code tokenPaid paid done reply)
    (h : Open code p) (asset : DSL.Exchange.token s = token.val) (fit : x < 2^256)
    (eq : outcome raw deps code sites collect perform gas paid peerInput peerOutput
      j p r x n token peer to fee = some o) (ok : o.exit.success = true) :
    accepts r (snapshot p) x n = true ∧ Delivered raw deps p o s
      (forward (snapshot p) peer to s r.exact x n) := by
  unfold outcome at eq
  obtain ⟨accepted,run⟩ := resume_success eq ok
  have delivered := forward_success charge logs (h.next _ _) asset fit run ok
  exact ⟨accepted,delivered⟩

end Hence.IR.Auto.ServiceRouteSettlement
