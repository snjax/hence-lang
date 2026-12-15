import FormalEVM.IR.Auto.ServiceTradeResult
import FormalEVM.DSL.Exchange.Trade.Admits
import FormalEVM.IR.Auto.ServiceTradeSource

/-! Replay the translated action on the replies fixed by the EVM trace.
    Both the statement about the price and the source postcondition must
    use the same payment observations, event and return bytes. -/
namespace FormalEVM.IR.Auto.ServiceTradeHistory
open World World.Execution ServiceTradeEntry ServiceSettlement
open DSL.Exchange.Full
open DSL.Service (Answer Program Translation)
open ServiceReserveHistory (Read effect)
set_option maxRecDepth 18000
set_option maxHeartbeats 350000

variable {prog : Program} {call : ServiceTradeEntry.Call} {v : Snapshot} {st : DSL.State}
  {token : Address} {n : Nat} {b q : Process} {o : Outcome} {raw deps} {limits : ServicePriceLimits.Targets}

def context (call : ServiceTradeEntry.Call) (v : Snapshot) (st : DSL.State) : DSL.Context :=
  {sender := v.caller, args := (order call v).args, read := st, static := false}

/-- Check the selector predicate against all named entries and the empty call.
    The table is only a proposal. The executable path checks its implementation. -/
def linked (raw : List Nat) (deps : DSL.Service.Imports) (routes : List ServiceTrades.Route)
    (limits : ServicePriceLimits.Targets) : Bool :=
  match DSL.Service.parse raw deps with
  | .error _ => false
  | .ok p =>
    ((limits.rules .ethToToken .input).select 0 true == ServiceTrades.receiveStrict p) &&
    routes.all (fun r =>
      (limits.rules (if r.ether then .ethToToken else .tokenToEth) r.exact).select
        (ServiceRoute.tag r.endpoint) false == r.strict)

def policy (limits : ServicePriceLimits.Targets) (call : ServiceTradeEntry.Call) (v : Snapshot) :=
  let t := trade call v
  limits.strict v.input t.direction t.exact

def Reduced (limits : ServicePriceLimits.Targets) (prog : Program) (call : ServiceTradeEntry.Call) (v : Snapshot) : Prop :=
  ∀ st rs, prog.execute (target call) (ambient v) (context call v st) rs =
    Trade.Build.start (order call v) (ambient v) st v.caller false rs (policy limits call v)

def model (limits : ServicePriceLimits.Targets) (call : ServiceTradeEntry.Call) (v : Snapshot) (st : DSL.State) (rs : List Answer) :=
  Liquidity.ask st rs [] (DSL.Exchange.token st) Liquidity.balanceOf [v.owner]
    (fun n => pricedModel limits call v n st)

theorem Reduced.admits (h : Reduced limits prog call v) (verified : prog.valid = true)
    (shape : prog.base.contract = DSL.Exchange.contract) (args : Arguments prog call v)
    (ok : (ambient v).Valid) (sender : v.caller < 2^160) (clean : DSL.Ambient.Clean st)
    (valid : DSL.Exchange.Valid st) (rs : List Answer) (out : DSL.Service.Outcome) (t : DSL.State) :
    prog.admits (target call) (ambient v) (context call v st) rs out t ↔
      model limits call v st rs = some (out,t) := by
  have matchPlan : Liquidity.Matches (ambient v) st
      (prog.execute (target call) (ambient v) (context call v st) rs) (model limits call v st rs) := by
    rw [h st rs]
    obtain ⟨nf,mf,dest,quiet⟩ := Trade.Order.bounds ok sender args.valid
    obtain ⟨ht,hn,hm⟩ := Trade.Order.values (a := ambient v) (s := st) (caller := v.caller)
      (static := false) (order call v)
    exact Trade.reserve (rs := rs) (trade call v).direction (trade call v).exact ok clean valid
      sender nf mf dest quiet args.free ht hn hm (policy limits call v)
  have addr : DSL.Ty.address.fits v.caller = true := decide_eq_true sender
  rw [DSL.Service.Program.admits,shape,← matchPlan]
  simp only [context,verified,ok,clean,addr,(valid.inject ok).pre,true_and]

def Executed (raw : List Nat) (deps : DSL.Service.Imports) (prog : Program)
    (limits : ServicePriceLimits.Targets) (call : ServiceTradeEntry.Call) (b : Process) (token : Address) (q : Process)
    (n : Nat) (o : Outcome) (st : DSL.State) : Prop :=
  let v := snapshot b
  Receipt raw deps q o fun rs trace words =>
    (∀ prior, pricedModel limits call v n st rs prior = some (⟨.success words,trace prior⟩,st)) ∧
    (DSL.Ambient.Clean st → DSL.Exchange.Valid st →
      prog.admits (target call) (ambient v) (context call v st) (.abi (.returned n) :: rs)
        ⟨.success words,trace [effect b.env.owner token n]⟩ st)

theorem Reduced.execute (h : Reduced limits prog call (snapshot b)) (verified : prog.valid = true)
    (shape : prog.base.contract = DSL.Exchange.contract) (args : Arguments prog call (snapshot b))
    (ok : (ambient (snapshot b)).Valid) (sender : (snapshot b).caller < 2^160)
    (coin : DSL.Exchange.token st = token.val) (read : Read b token q.observations n)
    (done : Delivered raw deps q o st (pricedModel limits call (snapshot b) n st)) :
    Executed raw deps prog limits call b token q n o st := by
  unfold Executed
  refine Receipt.map done ?_
  intro rs trace words agree
  refine ⟨agree,?_⟩
  intro clean valid
  rw [h.admits verified shape args ok sender clean valid]
  have fits : Liquidity.balanceOf.output.fits n = true := decide_eq_true read.fit
  simp only [model,Liquidity.ask,coin,fits,↓reduceIte]
  exact agree [effect b.env.owner token n]

open Trade.Build Liquidity in
theorem receive {code layout ts receiver hs routes query locks}
    (c : ServiceTrades.Certificate raw deps code layout ts receiver hs routes query locks)
    (src : Translation raw deps prog) (ok : accepted none v)
    (bound : policy limits none v = ServiceTrades.receiveStrict prog) : Reduced limits prog none v := by
  intro st rs
  rw [show target none = .empty from rfl, c.receive_model src, bound]
  change (Trade.Build.entry .receive (ServiceTrades.receiveStrict prog)).body.run [] (Liquidity.frame
    (ambient v) st v.caller [] false) {pending := rs} = _
  have pos : 0 < v.input.value := ok
  simp [Trade.Build.entry, outputs, actions, values, ether, order, Trade.Order.trade, Trade.Build.start, quantity, destination,
    run_start,run_check,run_demand, DSL.Expr.eval,timestamp,Term.value,DSL.Ambient.inject,frame,
    Trade.Order.args,ambient,pos, Trade.Build.bound]

theorem reduce {code layout ts receiver hs routes query locks f}
    (c : ServiceTradeEntry.Certificate raw deps code layout ts receiver hs routes query locks)
    (src : Translation raw deps prog) (sel : Selected routes call f) (ok : accepted call v)
    (rules : linked raw deps routes limits = true) (input : v.input = Pure.input f) :
    Reduced limits prog call v := by
  unfold linked at rules
  rw [ServiceReplay.translated src] at rules
  obtain ⟨recv, all⟩ := Bool.and_eq_true_iff.mp rules
  cases call with
  | none =>
    apply receive c.toCertificate src ok
    have empty : v.input.data = [] := by rw [input]; exact sel
    change (limits.rules .ethToToken .input).select (Region.sig v.input) (v.input.data.length == 0) = _
    rw [Region.sig,empty]
    exact eq_of_beq recv
  | some r =>
    have tag : Region.sig v.input = ServiceRoute.tag r.endpoint := by rw [input]; exact sel.2
    have full : (v.input.data.length == 0) = false := by
      have len := ok.1
      simp only [beq_eq_false_iff_ne]; omega
    have rule := eq_of_beq (List.all_eq_true.mp all r sel.1)
    have chosen : policy limits (some r) v = r.strict := by
      cases eth : r.ether <;> cases side : r.exact <;>
        simp [policy,trade,order,Trade.Order.trade,ServicePriceLimits.Targets.strict,tag,full,eth,side] at rule ⊢ <;>
        exact rule
    intro st rs
    rw [chosen]
    exact c.pricing.reduction src r sel.1 ok st false rs

end FormalEVM.IR.Auto.ServiceTradeHistory
