import FormalEVM.Market.Direct.ExactPrice
import FormalEVM.Market.Direct.Checked

/-! An independent evaluator for the nine ETH ↔ token entry points.
    It takes the real frame and journal, without a DSL source, receipt or
    oracle for the answer. Only actual child calls invoke Execution.run. -/
namespace FormalEVM.Market.Direct
open World World.Execution
open Liquidity (Origin Live)
set_option maxRecDepth 40000
set_option maxHeartbeats 750000

namespace Meter

def trade (j : State) (token : Address) (d : Snapshot) (k : Arm) (p : Process) : Option Outcome :=
  if k.accepted d then
    if p.env.readOnly then some ⟨j,.exception,0,p.observations⟩
    else
      let q := requesting d k p
      if p.env.gas < checkFee k + 122 ∨ q.env.gas < Query.fee q then
        some ⟨j,.exception,0,p.observations⟩
      else Exact.query j q token (k.top d) k.reserve (k.rest d) (priced j token d k)
  else Gate.rejected j p (abortFee d k + 5)

theorem traded {o : Origin} {p : Process} {k : Arm} {d : Snapshot} {sig : Nat}
    (img : image p = code) (direct : p.env.codeAt = p.env.owner)
    (same : p.env.owner = o.pool)
    (rep : Exchange.Represents o.scope (Liquidity.localState p) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (snap : snapshot p = d) (cpu : p.cpu = ⟨k.pc,[sig],[]⟩)
    (ok : (env d).Valid) :
    eval o.entry p = trade o.entry (asset o.source valid) d k p := by
  unfold trade
  cases accept : k.accepted d with
  | false => exact ((inspected k d sig).rejectedExact accept img snap cpu o.entry).2
  | true =>
    cases ro : p.env.readOnly with
    | true => exact static img snap cpu accept ro o.entry
    | false =>
      have slot : (project p.journal p.env.owner).current 0 = (asset o.source valid).val :=
        rep.token
      have live : Live o (requesting d k p) o.source :=
        ⟨img,same,direct,ro,Gate.acquired (guardStart d k p),rep,valid⟩
      rw [launched img snap cpu accept ro slot o.entry]
      simp only [Arm.accepted,Bool.and_eq_true] at accept
      have transfer := query (k:=k) live snap rfl ok ((k.clean_iff d).mp accept.1.2) accept.2
      rw [transfer]
      rfl

def token (j : State) (owner : Address) : Address :=
  ⟨(project j owner).current 0 % 2^160,Nat.mod_lt _ (by decide)⟩

private theorem slot {o : Origin} {f : Frame}
    (same : f.owner = o.pool)
    (rep : Exchange.Represents o.scope (project o.entry o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source) :
    token o.entry f.owner = asset o.source valid := by
  rw [same]
  apply Fin.ext
  change (project o.entry o.pool).current 0 % 2^160 = DSL.Exchange.token o.source
  rw [rep.token, Nat.mod_eq_of_lt valid.metadata.token]

theorem atEntry (k : Arm) (o : Origin) (f : Frame) (fee sig : Nat)
    (img : o.entry.ledger.code f.codeAt = code) (direct : f.codeAt = f.owner)
    (same : f.owner = o.pool)
    (rep : Exchange.Represents o.scope (project o.entry o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256)
    (credited : f.value ≤ o.entry.ledger.balance f.owner) :
    let p := next (start o.entry f) fee ⟨k.pc,[sig],[]⟩ o.entry
    eval o.entry p = trade o.entry (token o.entry f.owner) (context o f) k p := by
  have ok : (env (context o f)).Valid :=
    ⟨f.owner.isLt,cash,o.entry.ledger.state.timestamp.isLt,credited⟩
  rw [slot same rep valid]
  rw [←same] at rep
  exact traded (p:=next (start o.entry f) fee ⟨k.pc,[sig],[]⟩ o.entry)
    (o:=o) (d:=context o f) (k:=k) (sig:=sig) img direct same rep valid rfl rfl ok

end Meter

def execute (k : Arm) (j : State) (f : Frame) : Option Outcome :=
  if j.ledger.state.transient f.owner 0 = 0 then
    if f.gas < IR.GatedBucket.fee plan f then some ⟨j,.exception,0,[]⟩
    else Meter.trade j (Meter.token j f.owner) (snapshot (start j f)) k (entered j f k.pc)
  else some (Gate.refusal j f.gas)

/-- No well-formed calldata or successful-call hypothesis. In particular
    malformed arguments have the cost of their first failed branch. -/
theorem exact (k : Arm) (o : Origin) (f : Frame)
    (img : o.entry.ledger.code f.codeAt = code) (direct : f.codeAt = f.owner)
    (same : f.owner = o.pool)
    (rep : Exchange.Represents o.scope (project o.entry o.pool) o.source)
    (valid : DSL.Exchange.Valid o.source)
    (cash : o.entry.ledger.balance f.owner < 2^256)
    (credited : f.value ≤ o.entry.ledger.balance f.owner) :
    continueAt o.entry f k.pc = execute k o.entry f := by
  unfold continueAt execute
  by_cases free : o.entry.ledger.state.transient f.owner 0 = 0
  · rw [ite_eq_left free,ite_eq_left free]
    by_cases low : f.gas < IR.GatedBucket.fee plan f
    · rw [ite_eq_left low,ite_eq_left low]
    rw [ite_eq_right low,ite_eq_right low]
    exact Meter.atEntry k o f (IR.GatedBucket.fee plan f) (IR.Region.sig (Pure.input f))
      img direct same rep valid cash credited
  · rw [ite_eq_right free,ite_eq_right free]

end FormalEVM.Market.Direct
