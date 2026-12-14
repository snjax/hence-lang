import FormalEVM.Market.Route.Factory
import FormalEVM.Market.Route.ABI

/-! The selected method may still see short or dirty calldata. We charge
the router first and use the same guarded DSL judgment for the entire
locked phase, including recursive entry and static execution. -/
namespace FormalEVM.Market.Route
open World World.Execution
open DSL.Exchange.Full.Liquidity (guarded stop)
open DSL.Exchange.Full (program)
open Liquidity (Live Origin Model)
set_option maxRecDepth 30000
set_option maxHeartbeats 900000

instance cleanDec (k : Kind) (i : EVM.Input) : Decidable (k.Clean i) := by
  unfold Kind.Clean
  rw [Kind.valid]
  infer_instance

def command (k : Kind) (d : Snapshot) (s : DSL.State) (locked ro : Bool) : Model :=
  if k.Clean d.input then
    fun rs => guarded s rs locked ((k.order d.input).active (ambient d)) ro
      (DSL.Exchange.Full.Route.quote (ambient d) s d.caller (k.order d.input) ro rs)
  else fun rs => stop s rs

variable {k : Kind} {o : Origin} {p : Process} {sig : Nat} {f : Frame}

theorem acquired (img : image p = code) (direct : p.env.codeAt = p.env.owner)
    (same : p.env.owner = o.pool) (rw : p.env.readOnly = false)
    (rep : Exchange.Represents o.scope (project p.journal o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source) :
    Live o (k.enter p) o.source := by
  rw [←same] at rep
  refine ⟨img,same,direct,rw,?_,rep,valid⟩
  simp [Gate.locked,Kind.enter,next,writeTransient]

theorem started (img : image p = code) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (direct : p.env.codeAt = p.env.owner) (same : p.env.owner = o.pool)
    (rep : Exchange.Represents o.scope (project p.journal o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source) (cash : (snapshot p).balance < 2^256) :
    Checks o p [] (command k (snapshot p) o.source false p.env.readOnly) := by
  by_cases ready : k.Ready (snapshot p)
  · cases rw : p.env.readOnly with
    | true =>
      unfold Checks
      rw [readOnly img cpu ready rw]
      exact .fault
    | false =>
      refine Checks.advance (entry img cpu ready rw) rfl ?_
      rw [command,ite_eq_left ready.1,ready.2]
      exact body (k:=k) (acquired img direct same rw rep valid) rfl ready cash
  obtain ⟨gas,_,finish⟩ := inactive img cpu ready o.entry
  unfold Checks
  rw [finish]
  refine Handles.rejected ?_
  unfold command
  split
  next clean =>
    have off : (k.order (snapshot p).input).active (ambient (snapshot p)) = false :=
      Bool.eq_false_iff.mpr (fun e => ready ⟨clean,e⟩)
    dsimp only
    rw [off,DSL.Exchange.Full.Route.inactive off]
    rfl
  · rfl

def context (o : Origin) (f : Frame) := snapshot (Execution.start o.entry f)

def locked (o : Origin) (f : Frame) : Bool := decide (o.entry.ledger.state.transient f.owner 0 ≠ 0)

def model (k : Kind) (o : Origin) (f : Frame) : Model :=
  command k (context o f) o.source (locked o f) f.readOnly

theorem busy_command (k : Kind) (d : Snapshot) (s : DSL.State) (ro : Bool) :
    command k d s true ro [] = some (⟨.failure .empty,[]⟩,s) := by
  unfold command; split <;> rfl

private theorem begun (k : Kind) (o : Origin) (f : Frame) (fee sig : Nat)
    (img : o.entry.ledger.code f.codeAt = code) (direct : f.codeAt = f.owner)
    (same : f.owner = o.pool)
    (rep : Exchange.Represents o.scope (project o.entry o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256) :
    Handles o [] [] (command k (context o f) o.source false f.readOnly)
      (eval o.entry (next (Execution.start o.entry f) fee ⟨k.pc,[sig],[]⟩ o.entry)) :=
  started (o:=o) (p:=next (Execution.start o.entry f) fee ⟨k.pc,[sig],[]⟩ o.entry)
    (k:=k) (sig:=sig) img rfl direct same rep valid cash

theorem checked (k : Kind) (o : Origin) (f : Frame)
    (img : o.entry.ledger.code f.codeAt = code) (direct : f.codeAt = f.owner)
    (same : f.owner = o.pool)
    (rep : Exchange.Represents o.scope (project o.entry o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256) :
    Handles o [] [] (model k o f) (continueAt o.entry f k.pc) := by
  unfold continueAt model locked
  split
  next free =>
    rw [free,show decide ((0:Nat) ≠ 0) = false by decide]
    split
    · exact .fault
    exact begun k o f (IR.GatedBucket.fee plan f) (IR.Region.sig (Pure.input f)) img direct same rep valid cash
  next busy =>
    rw [decide_eq_true busy]
    unfold Gate.refusal
    split
    · exact .fault
    exact Handles.revert (o:=o) (m:=command k (context o f) o.source true f.readOnly) (tr:=[])
      (obs:=[]) (gas:=f.gas-120) (busy_command k (context o f) o.source f.readOnly)

theorem admits_iff (k : Kind) (o : Origin) (f : Frame)
    (valid : DSL.Exchange.Valid o.source) (clean : DSL.Ambient.Clean o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256)
    (credited : f.value ≤ o.entry.ledger.balance f.owner)
    (decoded : k.Clean (Pure.input f)) (rs : List DSL.Service.Answer)
    (out : DSL.Service.Outcome) (t : DSL.State) :
    let d := k.order (Pure.input f)
    let a := ambient (context o f)
    program.guardedAdmits (locked o f) (d.active a) (.named k.endpoint.name) a
      {sender := f.sender.val,args := d.args,read := o.source,static := f.readOnly} rs out t ↔
      model k o f rs = some (out,t) := by
  have ok : (ambient (context o f)).Valid :=
    ⟨f.owner.isLt,cash,o.entry.ledger.state.timestamp.isLt,credited⟩
  dsimp only
  rw [k.name (Pure.input f),model,command,ite_eq_left (show k.Clean (context o f).input from decoded)]
  exact DSL.Exchange.Full.Route.guarded_iff ok clean valid f.sender.isLt decoded.2

end FormalEVM.Market.Route
