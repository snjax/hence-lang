import FormalEVM.IR.Auto.ServicePaymentReplay
import FormalEVM.IR.Auto.ServiceSettlement
import FormalEVM.IR.Auto.ServiceSuccess

/-! Recover the entire successful settlement from the same concrete outcome
    as the reserve read. Model replies are forced by executed child frames.
    The partial replay profile still has separate obligations for failures,
    routed continuation and composition across transactions. -/
namespace FormalEVM.IR.Auto.ServiceSettlement
open EVM World.Execution ServicePriceLimits ServicePaymentResult
open World hiding Bytes
open DSL.Exchange.Full
open DSL.Service (Answer Effect)
open ServiceCompletion (declaration settled)
set_option maxRecDepth 16000
set_option maxHeartbeats 240000

abbrev Model := List Answer → Liquidity.Trace → Liquidity.Verdict

def Receipt (raw : List Nat) (deps : DSL.Service.Imports) (p : Process) (o : Outcome)
    (post : List Answer → (Liquidity.Trace → Liquidity.Trace) → List Nat → Prop) : Prop :=
  (project o.pending p.env.owner).current = (project p.journal p.env.owner).current ∧
  o.pending.ledger.state.transient p.env.owner 0 = 0 ∧
  ∃ answers calls logs words name sold bought,
    let args := [p.env.sender.val,sold,bought]
    Payments p.env.owner p.observations answers calls o.observed logs ∧
    declaration (ServiceCompletion.event raw deps name) name = true ∧
    o.exit = .returned (words.flatMap (write 32)) ∧
    o.pending.ledger.state.logs = logs ++ [encodeLog p.env.owner ⟨ServiceCompletion.event raw deps name,args⟩] ∧
    post answers (fun prior => prior ++ calls ++ [.log name args]) words

theorem Receipt.map {raw deps p o} {source dest} (h : Receipt raw deps p o source)
    (applyPost : ∀ answers trace words, source answers trace words → dest answers trace words) :
    Receipt raw deps p o dest := by
  obtain ⟨state,free,rs,cs,ls,ws,name,sold,bought,pay,decl,exit,logs,post⟩ := h
  exact ⟨state,free,rs,cs,ls,ws,name,sold,bought,pay,decl,exit,logs,applyPost _ _ _ post⟩

def Delivered (raw : List Nat) (deps : DSL.Service.Imports) (p : Process) (o : Outcome)
    (s : DSL.State) (model : Model) : Prop :=
  Receipt raw deps p o fun answers trace words =>
    ∀ prior, model answers prior = some (⟨.success words,trace prior⟩,s)

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {reject perform gas sendEth collect ethPaid tokenPaid done reply : Nat} {out : Targets}
  {p q : Process} {j : State} {o : Outcome} {token to : Address} {x cost : Nat}
  {s : DSL.State} {d : Decision}

theorem close {fee sold bought : Nat} {bytes : Bytes} {words : List Nat}
    {name : String} {answers : List Answer} {calls : Liquidity.Trace} {model : Model}
    (eq : Gate.finalResult j q fee (settled q (ServiceCompletion.event raw deps name) sold bought)
      (.returned bytes) = some o) (ok : o.exit.success = true)
    (decl : declaration (ServiceCompletion.event raw deps name) name = true)
    (state : (project q.journal q.env.owner).current = (project p.journal p.env.owner).current)
    (owner : q.env.owner = p.env.owner) (sender : q.env.sender = p.env.sender)
    (history : Payments p.env.owner p.observations answers calls q.observations q.journal.ledger.state.logs)
    (encoded : bytes = words.flatMap (write 32))
    (agrees : ∀ prior, model answers prior = some (⟨.success words,prior ++ calls ++
      [.log name [p.env.sender.val,sold,bought]]⟩,s)) : Delivered raw deps p o s model := by
  unfold Gate.finalResult at eq
  split at eq
  · cases eq; contradiction
  cases eq
  refine ⟨?_,?_,_,_,_,words,name,sold,bought,history,decl,congrArg Exit.returned encoded,?_,agrees⟩
  · rw [owner] at state
    exact state
  · change (if p.env.owner = q.env.owner ∧ (0:Nat) = 0 then 0 else _) = 0
    rw [ite_eq_left ⟨owner.symm,rfl⟩]
  · change q.journal.ledger.state.logs ++ [encodeLog q.env.owner
      ⟨ServiceCompletion.event raw deps name,[q.env.sender.val,sold,bought]⟩] = _
    rw [sender,owner]

def interpret (b : Snapshot) (to : Address) (s : DSL.State) (d : Decision) : Model :=
  fun rs tr => d.interpret (ServiceTradeEntry.ambient b) s b.caller to.val b.input false rs tr

private theorem wordsToken (b : Bytes) (x : Nat) :
    (if b.length = 0 then [] else write 32 x) =
    (if b.length = 0 then [] else [x]).flatMap (write 32) := by
  split <;> simp

theorem wordsEth (x : Nat) : write 32 x = [x].flatMap (write 32) := by simp

theorem data_next (p : Process) (n : Nat) (f : EVM.Frame) (j : State) :
    (next p n f j).env.data = p.env.data := rfl
theorem value_next (p : Process) (n : Nat) (f : EVM.Frame) (j : State) :
    (next p n f j).env.value = p.env.value := rfl
theorem obs_next (p : Process) (n : Nat) (f : EVM.Frame) (j : State) :
    (next p n f j).observations = p.observations := rfl
theorem journal_next (p : Process) (n : Nat) (f : EVM.Frame) (j : State) :
    (next p n f j).journal = j := rfl

attribute [local irreducible] ServiceCompletion.event Gate.finalResult ServiceEmit.block settled
theorem settle_success (shared : ServicePayout.Shared code reject perform gas)
    (logs : ServiceCompletion.Certificate raw deps code tokenPaid ethPaid done reply)
    (h : Open code p) (asset : DSL.Exchange.token s = token.val)
    (fit : d.valid (Pure.input p.env))
    (eq : settle raw deps code reject out perform gas sendEth collect ethPaid tokenPaid
      j p token to x cost d = some o) (ok : o.exit.success = true) :
    Delivered raw deps p o s (interpret (snapshot p) to s d) := by
  have events := logs.actual
  simp only [ServiceCompletion.check,ServiceCompletion.tokenBlock,ServiceCompletion.ethBlock,
    Bool.and_eq_true] at events
  have tokenLog := events.1.1.2.1.1.1
  have ethLog := events.1.2.1.1.1
  clear events
  cases d <;> simp only [settle,Decision.valid] at eq fit
  · exact (impossibleRejection eq ok).elim
  case' refund => have fit : read 32 (p.env.data.drop 4) < modulus := EVM.read_lt 32 _
  all_goals
    replay_payments eq with ok using shared, h, fit
      giving q, finish, hist, same, owner, sender, _, data
    simp only [ServicePayEth.atCall,ServicePayout.packed,
      nextOwner,nextSender,data_next,value_next,obs_next,journal_next] at hist same owner sender data
    first
    | payment_op finish is ServiceCompletion.tokenResult
      unfold ServiceCompletion.tokenResult at finish
      rw [data] at finish
      refine close (p:=p) (q:=q) finish ok tokenLog same owner sender hist (wordsToken _ _) ?_
    | unfold ServiceDirectEth.receipt at finish
      refine close (p:=p) (q:=q) finish ok ethLog same owner sender hist (wordsEth _) ?_
    intro prior
    simp only [interpret,Decision.interpret,Trade.sellETH,Trade.pay,Trade.sellToken,
        Liquidity.ask,Liquidity.send,Trade.accept,Bool.false_eq_true,↓reduceIte,
        Bool.false_and,asset,List.append_assoc,List.nil_append,List.cons_append,List.isEmpty]
    rfl

open ServiceTradeEntry in
/-- The DSL runs on the reserve and the response stream actually observed by
    this execution, including silent ETH receipts and refunds. -/
def pricedModel (out : Targets) (call : ServiceTradeEntry.Call) (v : Snapshot) (n : Nat) (st : DSL.State) : Model :=
  let t := ServiceTradeEntry.trade call v
  fun rs tr => Trade.priced (ambient v) st v.caller t false rs tr
    (DSL.Exchange.ordered t.direction t.exact (v.balance - v.input.value) n t.amount) (out.strict v.input t.direction t.exact)

open ServiceTradeEntry in
theorem pricedModel_eq {call : ServiceTradeEntry.Call} {v : Snapshot} {n : Nat}
    (src : Agrees call v) (recipient : to.val = (ServiceTradeEntry.trade call v).recipient)
    (price : ServiceQuoteResult.quote v (ServiceTradeEntry.trade call v).direction (ServiceTradeEntry.trade call v).exact n = .success x) :
    pricedModel out call v n s =
      interpret v to s (choose v.input x (ServiceTradeEntry.trade call v).limit (ServiceTradeEntry.trade call v).direction (ServiceTradeEntry.trade call v).exact
        (out.strict v.input (ServiceTradeEntry.trade call v).direction (ServiceTradeEntry.trade call v).exact)).2 := by
  funext answers prior
  have link := src s false answers prior n (out.strict v.input (trade call v).direction (trade call v).exact)
  rw [price] at link
  unfold interpret
  rw [recipient]
  exact link.symm

open ServiceTradeEntry in
theorem Certificate.deliver {query exit locks sites} {call : ServiceTradeEntry.Call} {site : ServiceReserve.Site}
    {resume head n : Nat} {xs : List Nat} {b : Process}
    (h : Certificate raw deps code query reject exit locks sites out
      perform gas sendEth collect ethPaid tokenPaid done reply)
    (owner : p.env.codeAt = p.env.owner) (src : Agrees call (snapshot p))
    (recipient : to.val = (ServiceTradeEntry.trade call (snapshot p)).recipient)
    (ready : ServiceQuoteResult.Ready code p token query reject exit site resume
      (ServiceTradeEntry.trade call (snapshot p)).direction (ServiceTradeEntry.trade call (snapshot p)).exact head xs b x)
    (price : ServiceQuoteResult.quote (snapshot p)
      (ServiceTradeEntry.trade call (snapshot p)).direction (ServiceTradeEntry.trade call (snapshot p)).exact n = .success x)
    (eq : outcome raw deps code reject out perform gas sendEth collect ethPaid tokenPaid j token to
      (ServiceTradeEntry.trade call (snapshot p)).direction (ServiceTradeEntry.trade call (snapshot p)).exact
      (ServiceTradeEntry.trade call (snapshot p)).limit b x = some o)
    (ok : o.exit.success = true) (asset : DSL.Exchange.token s = token.val) :
    Delivered raw deps b o s (pricedModel out call (snapshot p) n s) := by
  rw [pricedModel_eq src recipient price]
  have path : Open code b := ⟨ready.img,by rw [ready.frame]; exact owner,ready.busy,ready.rw⟩
  let t := ServiceTradeEntry.trade call (snapshot p)
  have paid := settle_success h.tokens.shared h.ether.logs path asset
    (validChoice (Pure.input b.env) x t.limit t.direction t.exact ready.fit
      (out.strict (Pure.input b.env) t.direction t.exact)) eq ok
  change Delivered _ _ _ _ _ (interpret (snapshot b) to s
    (choose (snapshot b).input x t.limit t.direction t.exact
      (out.strict (snapshot b).input t.direction t.exact)).2) at paid
  rw [ready.snap] at paid
  exact paid

end FormalEVM.IR.Auto.ServiceSettlement
