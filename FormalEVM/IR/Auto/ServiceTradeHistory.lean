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
  {token : Address} {n : Nat} {b q : Process} {o : Outcome} {raw deps}

def context (call : ServiceTradeEntry.Call) (v : Snapshot) (st : DSL.State) : DSL.Context :=
  {sender := v.caller, args := (order call v).args, read := st, static := false}

def Reduced (prog : Program) (call : ServiceTradeEntry.Call) (v : Snapshot) : Prop :=
  ∀ st rs, prog.execute (target call) (ambient v) (context call v st) rs =
    Trade.Build.start (order call v) (ambient v) st v.caller false rs

def model (call : ServiceTradeEntry.Call) (v : Snapshot) (st : DSL.State) (rs : List Answer) :=
  Liquidity.ask st rs [] (DSL.Exchange.token st) Liquidity.balanceOf [v.owner]
    (fun n => pricedModel call v n st)

theorem Reduced.admits (h : Reduced prog call v) (verified : prog.valid = true)
    (shape : prog.base.contract = DSL.Exchange.contract) (args : Arguments prog call v)
    (ok : (ambient v).Valid) (sender : v.caller < 2^160) (clean : DSL.Ambient.Clean st)
    (valid : DSL.Exchange.Valid st) (rs : List Answer) (out : DSL.Service.Outcome) (t : DSL.State) :
    prog.admits (target call) (ambient v) (context call v st) rs out t ↔
      model call v st rs = some (out,t) := by
  have matchPlan : Liquidity.Matches (ambient v) st
      (prog.execute (target call) (ambient v) (context call v st) rs) (model call v st rs) := by
    rw [h st rs]
    obtain ⟨nf,mf,dest,quiet⟩ := Trade.Order.bounds ok sender args.valid
    obtain ⟨ht,hn,hm⟩ := Trade.Order.values (a := ambient v) (s := st) (caller := v.caller)
      (static := false) (order call v)
    exact Trade.reserve (rs := rs) (trade call v).direction (trade call v).exact ok clean valid
      sender nf mf dest quiet args.free ht hn hm
  have addr : DSL.Ty.address.fits v.caller = true := decide_eq_true sender
  rw [DSL.Service.Program.admits,shape,← matchPlan]
  simp only [context,verified,ok,clean,addr,(valid.inject ok).pre,true_and]

def Executed (raw : List Nat) (deps : DSL.Service.Imports) (prog : Program)
    (call : ServiceTradeEntry.Call) (b : Process) (token : Address) (q : Process)
    (n : Nat) (o : Outcome) (st : DSL.State) : Prop :=
  let v := snapshot b
  Receipt raw deps q o fun rs trace words =>
    (∀ prior, pricedModel call v n st rs prior = some (⟨.success words,trace prior⟩,st)) ∧
    (DSL.Ambient.Clean st → DSL.Exchange.Valid st →
      prog.admits (target call) (ambient v) (context call v st) (.abi (.returned n) :: rs)
        ⟨.success words,trace [effect b.env.owner token n]⟩ st)

theorem Reduced.execute (h : Reduced prog call (snapshot b)) (verified : prog.valid = true)
    (shape : prog.base.contract = DSL.Exchange.contract) (args : Arguments prog call (snapshot b))
    (ok : (ambient (snapshot b)).Valid) (sender : (snapshot b).caller < 2^160)
    (coin : DSL.Exchange.token st = token.val) (read : Read b token q.observations n)
    (done : Delivered raw deps q o st (pricedModel call (snapshot b) n st)) :
    Executed raw deps prog call b token q n o st := by
  unfold Executed
  refine Receipt.map done ?_
  intro rs trace words agree
  refine ⟨agree,?_⟩
  intro clean valid
  rw [h.admits verified shape args ok sender clean valid]
  have fits : Liquidity.balanceOf.output.fits n = true := decide_eq_true read.fit
  simp only [model,Liquidity.ask,coin,fits,↓reduceIte]
  exact agree [effect b.env.owner token n]

theorem receive {code layout ts receiver hs routes query locks}
    (c : ServiceTrades.Certificate raw deps code layout ts receiver hs routes query locks)
    (src : Translation raw deps prog) (ok : accepted none v) : Reduced prog none v := by
  intro st rs
  rw [show target none = .empty from rfl, c.receive_model src]
  change DSL.Exchange.Full.program.execute Trade.Order.receive.target (ambient v)
    {sender := v.caller,args := Trade.Order.receive.args,read := st,static := false} rs = _
  rw [Trade.Build.gate .receive _ _ _ _ _ (by trivial),
    ite_eq_left (show Trade.Order.receive.active (ambient v) = true from decide_eq_true ok)]
  rfl

theorem reduce {code layout ts receiver hs routes query locks f}
    (c : ServiceTradeEntry.Certificate raw deps code layout ts receiver hs routes query locks)
    (src : Translation raw deps prog) (sel : Selected routes call f) (ok : accepted call v) :
    Reduced prog call v := by
  cases call with
  | none => exact receive c.toCertificate src ok
  | some r => exact fun st rs => c.pricing.reduction src r sel.1 ok st false rs

end FormalEVM.IR.Auto.ServiceTradeHistory
