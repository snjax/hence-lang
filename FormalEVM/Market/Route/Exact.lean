import FormalEVM.Market.Route.Exact.Factory
import FormalEVM.Market.Route.Checked

/-! Exact gas and child composition for the eight routed methods.
    Only child calls use the EVM interpreter in the costed description.
    No parent step, exception or unsupported result is supplied by an oracle. -/
namespace FormalEVM.Market.Route
open World World.Execution
open Liquidity (Origin)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000

namespace Costed

instance readyDec (k : Kind) (d : Snapshot) : Decidable (k.Ready d) := by
  unfold Kind.Ready
  infer_instance

def beginAt (k : Kind) (o : Origin) (p : Process) : Option Outcome :=
  if k.Ready (snapshot p) then
    if p.env.readOnly then some ⟨o.entry,.exception,0,p.observations⟩
    else Market.Exact.low o.entry p k.cost (body o.entry (k.enter p) k o.source)
  else Gate.rejected o.entry p (k.frontFee (snapshot p)+5)

theorem beginAt_eq {k : Kind} {o : Origin} {p : Process} {sig : Nat}
    (img : image p = code) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (direct : p.env.codeAt = p.env.owner) (same : p.env.owner = o.pool)
    (rep : Exchange.Represents o.scope (project p.journal o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source) (cash : (snapshot p).balance < 2^256) :
    eval o.entry p = beginAt k o p := by
  unfold beginAt
  split
  next ready =>
    cases rw : p.env.readOnly with
    | true => exact readOnly img cpu ready rw o.entry
    | false =>
      exact Market.Exact.adv (entry img cpu ready rw)
        (body_eq (k:=k) (acquired img direct same rw rep valid) rfl ready cash o.entry)
  next off => exact (inactive_eq img cpu off o.entry).2

/-- Full costed continuation after the router chooses this selector.
    A missing child interpretation propagates as none. Depth refusal,
    malformed replies and child reverts are distinct executed branches. -/
def execute (k : Kind) (o : Origin) (f : Frame) : Option Outcome :=
  if o.entry.ledger.state.transient f.owner 0 = 0 then
    if f.gas < IR.GatedBucket.fee plan f then some ⟨o.entry,.exception,0,[]⟩
    else beginAt k o (entered o.entry f k.pc)
  else some (Gate.refusal o.entry f.gas)

private theorem begun (k : Kind) (o : Origin) (f : Frame) (fee sig : Nat)
    (img : o.entry.ledger.code f.codeAt = code) (direct : f.codeAt = f.owner)
    (same : f.owner = o.pool)
    (rep : Exchange.Represents o.scope (project o.entry o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256) :
    let p := next (Execution.start o.entry f) fee ⟨k.pc,[sig],[]⟩ o.entry
    eval o.entry p = beginAt k o p :=
  beginAt_eq (p:=next (Execution.start o.entry f) fee ⟨k.pc,[sig],[]⟩ o.entry)
    (k:=k) (sig:=sig) img rfl direct same rep valid cash

end Costed

theorem exactResult (k : Kind) (o : Origin) (f : Frame)
    (img : o.entry.ledger.code f.codeAt = code) (direct : f.codeAt = f.owner)
    (same : f.owner = o.pool)
    (rep : Exchange.Represents o.scope (project o.entry o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256) :
    continueAt o.entry f k.pc = Costed.execute k o f := by
  unfold continueAt Costed.execute
  split
  · split
    · rfl
    exact Costed.begun k o f (IR.GatedBucket.fee plan f) (IR.Region.sig (Pure.input f))
      img direct same rep valid cash
  · rfl

def Exact (k : Kind) (o : Origin) (f : Frame) (out : Option Outcome) : Prop :=
  out = Costed.execute k o f ∧ Handles o [] [] (model k o f) out

theorem certified (k : Kind) (o : Origin) (f : Frame)
    (img : o.entry.ledger.code f.codeAt = code) (direct : f.codeAt = f.owner)
    (same : f.owner = o.pool)
    (rep : Exchange.Represents o.scope (project o.entry o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256) :
    Exact k o f (continueAt o.entry f k.pc) :=
  ⟨exactResult k o f img direct same rep valid cash,checked k o f img direct same rep valid cash⟩

end FormalEVM.Market.Route
