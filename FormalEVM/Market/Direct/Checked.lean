import FormalEVM.Market.Direct.Reserve
import FormalEVM.Market.Direct.ABI
import FormalEVM.DSL.Exchange.Liquidity.Guard

/-! The initial code and call frame determine which operation is requested,
    its arguments and source. Both the recipient and token contract may run
    arbitrary code. The only unsupported case is an unsupported child. -/
namespace FormalEVM.Market.Direct
open World World.Execution
open Liquidity (Origin Model)
open DSL.Exchange.Full.Liquidity (guarded stop)
open DSL.Exchange.Full (program)
open DSL.Exchange.Full.Trade (quote)
set_option maxRecDepth 30000
set_option maxHeartbeats 900000

def context (o : Origin) (f : Frame) := snapshot (start o.entry f)

def locked (o : Origin) (f : Frame) : Bool :=
  decide (o.entry.ledger.state.transient f.owner 0 ≠ 0)

def requested (k : Arm) (o : Origin) (d : Snapshot) (busy ro : Bool) : Model :=
  let order := k.order d
  fun rs => guarded o.source rs busy (order.active (env d)) ro
    (quote (env d) o.source d.caller order ro rs)

def model (k : Arm) (o : Origin) (f : Frame) : Model :=
  requested k o (context o f) (locked o f) f.readOnly

private theorem onward {sig : Nat} {p : Process} {d : Snapshot} {k : Arm} {o : Origin}
    (img : image p = code) (direct : p.env.codeAt = p.env.owner)
    (same : p.env.owner = o.pool)
    (rep : Exchange.Represents o.scope (Liquidity.localState p) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (snap : snapshot p = d) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (ok : (env d).Valid) (abi : k.width ≤ d.input.data.length ∧ k.clean d = true)
    (empty : k = .receive ↔ d.input.data.length = 0) :
    Handles o p.observations [] (requested k o d false p.env.readOnly) (eval o.entry p) := by
  have ready : k.accepted d = (k.order d).active (env d) := by
    simp only [Arm.accepted,abi.1,decide_true,abi.2,Bool.true_and]
  cases active : (k.order d).active (env d) with
  | false =>
    obtain ⟨gas,_,fail⟩ := declined img snap cpu (ready.trans active) o.entry
    rw [fail]
    apply Handles.rejected
    simp only [requested,guarded,active,quote,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  | true =>
    cases ro : p.env.readOnly with
    | true =>
      rw [static img snap cpu (ready.trans active) ro o.entry]
      refine Or.inr ⟨[],[],[],.failure .staticViolation,o.source,[],.nil,(List.append_nil _).symm,?_,
        rfl,rfl,rfl,.inr ⟨rfl,rfl,rfl⟩⟩
      simp only [requested,guarded,active,Bool.true_and,Bool.false_eq_true,↓reduceIte]
      rfl
    | false =>
      have run := Checks.beginTrade (o:=o) img same direct ro rep valid snap cpu ok
        (ready.trans active) empty
      simp only [requested,guarded,Bool.and_false,Bool.false_eq_true,↓reduceIte]
      exact run

private theorem current (k : Arm) (o : Origin) (f : Frame)
    (fee sig : Nat) (img : o.entry.ledger.code f.codeAt = code) (direct : f.codeAt = f.owner)
    (same : f.owner = o.pool)
    (rep : Exchange.Represents o.scope (project o.entry o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256)
    (credited : f.value ≤ o.entry.ledger.balance f.owner)
    (abi : k.width ≤ f.data.length ∧ k.clean (context o f) = true)
    (empty : k = .receive ↔ f.data.length = 0) :
    (unlocked : locked o f = false) →
    Handles o [] [] (model k o f) (eval o.entry
      (next (start o.entry f) fee ⟨k.pc,[sig],[]⟩ o.entry)) := by
  intro unlocked
  have ok : (env (context o f)).Valid :=
    ⟨f.owner.isLt,cash,o.entry.ledger.state.timestamp.isLt,credited⟩
  rw [←same] at rep
  rw [model, unlocked]
  exact onward (p:=next (start o.entry f) fee ⟨k.pc,[sig],[]⟩ o.entry)
    (o:=o) (d:=context o f) (k:=k) (sig:=sig) img direct same rep valid rfl rfl ok abi empty

private theorem busy (k : Arm) (o : Origin) (f : Frame) (held : locked o f = true) :
    Handles o [] [] (model k o f) (some (Gate.refusal o.entry f.gas)) := by
  unfold Gate.refusal
  split
  · exact .fault
  refine Handles.revert ?_
  simp only [model,requested,guarded,held,↓reduceIte]
  rfl

theorem checked (k : Arm) (o : Origin) (f : Frame)
    (img : o.entry.ledger.code f.codeAt = code) (direct : f.codeAt = f.owner)
    (same : f.owner = o.pool)
    (rep : Exchange.Represents o.scope (project o.entry o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256)
    (credited : f.value ≤ o.entry.ledger.balance f.owner)
    (abi : k.width ≤ f.data.length ∧ k.clean (context o f) = true)
    (empty : k = .receive ↔ f.data.length = 0) :
    Handles o [] [] (model k o f) (continueAt o.entry f k.pc) := by
  unfold continueAt
  by_cases h : o.entry.ledger.state.transient f.owner 0 = 0
  · rw [ite_eq_left h]
    by_cases low : f.gas < IR.GatedBucket.fee plan f
    · rw [ite_eq_left low]; exact Handles.fault
    rw [ite_eq_right low]
    exact current k o f (IR.GatedBucket.fee plan f) (IR.Region.sig (Pure.input f))
      img direct same rep valid cash credited abi empty (by simp [locked,h])
  · rw [ite_eq_right h]
    exact busy k o f (decide_eq_true h)

theorem admits_iff (k : Arm) (o : Origin) (f : Frame)
    (valid : DSL.Exchange.Valid o.source) (clean : DSL.Ambient.Clean o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256)
    (credited : f.value ≤ o.entry.ledger.balance f.owner)
    (abi : k.width ≤ f.data.length ∧ k.clean (context o f) = true)
    (rs : List DSL.Service.Answer) (out : DSL.Service.Outcome) (t : DSL.State) :
    let order := k.order (context o f)
    let a := Exchange.ambient o.entry f
    program.guardedAdmits (locked o f) (order.active a) order.target a
      {sender := f.sender.val,args := order.args,read := o.source,static := f.readOnly} rs out t ↔
      model k o f rs = some (out,t) := by
  have ok : (Exchange.ambient o.entry f).Valid :=
    ⟨f.owner.isLt,cash,o.entry.ledger.state.timestamp.isLt,credited⟩
  exact DSL.Exchange.Full.Liquidity.guarded_iff
    (DSL.Exchange.Full.Trade.admits_iff ok clean valid f.sender.isLt
      ((k.clean_iff (context o f)).mp abi.2))

end FormalEVM.Market.Direct
