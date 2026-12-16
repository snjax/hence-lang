import FormalEVM.IR.Auto.ServiceLocal
import FormalEVM.IR.Auto.ServiceRevertHistory
import FormalEVM.Market.InheritedReturn
import FormalEVM.Market.BaseResult

/-! Total, metered correspondence for every inherited local endpoint.
    The cap is a sufficient frame budget including dispatch. It is
    neither an estimate of actual cost nor an intrinsic gas charge. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full World World.Execution

set_option maxRecDepth 16000
set_option maxHeartbeats 500000
attribute [local irreducible] run project Exchange.localResult

def LocalExit (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State)
    (m : Exchange.Method) (cap : Nat) (out : DSL.Outcome) (t : DSL.State) : Prop :=
  match out.result with
  | .success n =>
    ∃ cost ≤ cap, run j f = some ⟨patch j f.owner (Exchange.changes j f m),
      .returned (Exchange.output m n),f.gas-cost,[]⟩ ∧
      DSL.Exchange.Valid t ∧ Exchange.Represents live (Exchange.changes j f m) t ∧
      LP.Emitted (context j f) (project j f.owner) out.trace (Exchange.changes j f m).logs
  | .failure .empty =>
    t = s ∧ ∃ cost ≤ cap, run j f = some ⟨j,.reverted [],f.gas-cost,[]⟩
  | .failure .staticViolation =>
    t = s ∧ f.readOnly = true ∧ run j f = some ⟨j,.exception,0,[]⟩
  | .failure (.typed ..) => False

def LocalOutcomes (p : DSL.Service.Program) (live : LP.Scope) (j : State) (f : Frame)
    (s : DSL.State) (m : Exchange.Method) (cap : Nat) : Prop :=
  let key := ServiceRoute.route p (Pure.input f)
  let c := ServiceReplay.frameArgs (snapshot (start j f)) f.readOnly s key.2
  ∃ out t, (∀ answers o u, p.admits key.1 (Exchange.ambient j f) c answers o u ↔
    answers = [] ∧ o = DSL.Service.liftOutcome (Exchange.method m).output out ∧ u = t) ∧
    LocalExit live j f s m cap out t

variable {actions : List Nat} {boot body : EVM.Bytes} {base total cap : Nat} {w : Witness}
  {p : DSL.Service.Program} {live : LP.Scope} {j : State} {f : Frame} {s t : DSL.State}
  {m : Exchange.Method}

private theorem enough {n : Nat} {rev : Bool} {data : EVM.Bytes} {st : EVM.Storage.State}
    (receipt : LocalReceipt j f n rev data st) (bound : n ≤ cap) (gas : cap ≤ f.gas) :
    ∃ cost ≤ cap, run j f = some ⟨patch j f.owner st,
      if rev then .reverted data else .returned data,f.gas-cost,[]⟩ := by
  obtain ⟨cost,need,price,limit,eq⟩ := receipt
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans limit (Nat.le_trans bound gas)))] at eq
  exact ⟨cost,Nat.le_trans price (Nat.le_trans limit bound),eq⟩

private theorem Checked.localAdmission (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p)
    (mem : m ∈ GetterReplay.methods ∨ m ∈ UpdateReplay.methods)
    (c : Chosen p (Pure.input f) (ServiceRoute.endpoint (Exchange.method m)))
    (dec : Exchange.Decodes m (Pure.input f)) (env : (Exchange.ambient j f).Valid)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s) (post : DSL.Ambient.Clean t)
    {out : DSL.Outcome} (model : Exchange.admits s (context j f) (Pure.input f) m out t)
    : let key := ServiceRoute.route p (Pure.input f)
      let c := ServiceReplay.frameArgs (snapshot (start j f)) f.readOnly s key.2
      ∀ answers o u, p.admits key.1 (Exchange.ambient j f) c answers o u ↔
        answers = [] ∧ o = DSL.Service.liftOutcome (Exchange.method m).output out ∧ u = t := by
  have facts : Exchange.localCall m ∧ DSL.Service.noCalls (Exchange.method m) = true := by
    unfold Exchange.localCall
    cases m <;> first | exact absurd mem (by decide) | decide
  have zero : (Exchange.ambient j f).value = 0 := dec.2.1.1
  have who : (context j f).caller < 2^160 := f.sender.isLt
  have eq := (Exchange.local_iff facts.1 dec who valid).mp model
  have blank : DSL.Ambient.Clean (Exchange.localResult s (context j f) (Pure.input f) m).2 :=
    by rw [←eq]; exact post
  obtain ⟨ok,baseEq⟩ := h.program src
  dsimp only
  rw [c.inheritedArgs]
  intro answers o u
  change p.admits (.named (Exchange.method m).name) (Exchange.ambient j f)
    (Exchange.localContext s (context j f) (Pure.input f) m) answers o u ↔ _
  rw [DSL.Service.Program.sameInherited ok DSL.Exchange.Full.valid baseEq (Exchange.found m)]
  have spec := Exchange.localSpec valid clean env zero facts.1 dec who blank o u
  rw [DSL.Service.Program.available (.inl rfl),←eq] at spec
  constructor
  · intro admitted
    have empty := DSL.Service.Program.localAnswers (Exchange.found m) zero facts.2 admitted
    subst answers
    exact ⟨rfl,spec.mp admitted⟩
  · rintro ⟨rfl,hout,hu⟩
    exact spec.mpr ⟨hout,hu⟩

theorem Checked.getterOutcomes (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (mem : m ∈ GetterReplay.methods)
    (c : Chosen p (Pure.input f) (w.describe (.getter m)))
    (allowed : ¬ ServiceReplay.denied p (Pure.input f))
    (img : j.ledger.code f.codeAt = body) (native : Calls.precompile f.codeAt = false)
    (free : ¬ Gate.locked j f.owner) (env : (Exchange.ambient j f).Valid)
    (rep : Exchange.Represents live (project j f.owner) s) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s) (uses : Exchange.Uses live (context j f) (Pure.input f) m)
    (gas : 2942 ≤ f.gas) : LocalOutcomes p live j f s m 2942 := by
  have dec := h.decodeGetter src allowed mem c
  obtain ⟨n,spec,tariff⟩ := h.views.run mem img native (Decidable.of_not_not free) dec rep valid uses
  have bound := GatedBucket.cost_bound h.views.decoding.admission.router.checked h.updates.bounded (Pure.input f)
  obtain ⟨cost,le,done⟩ := enough tariff.current (by unfold Bucket.gateCost; split <;> omega) gas
  have shape := getterShape (j := j) (f := f) mem n
  refine ⟨_,_,h.localAdmission src (.inl mem) c dec env valid clean clean
    ((spec _ _).mpr ⟨rfl,rfl⟩),⟨cost,le,?_,valid,rep.same shape.2.2,shape.2.1⟩⟩
  rw [shape.1]
  exact done

theorem Checked.updateOutcomes (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (mem : m ∈ UpdateReplay.methods)
    (c : Chosen p (Pure.input f) (w.describe (.update m)))
    (allowed : ¬ ServiceReplay.denied p (Pure.input f))
    (img : j.ledger.code f.codeAt = body) (native : Calls.precompile f.codeAt = false)
    (free : ¬ Gate.locked j f.owner) (env : (Exchange.ambient j f).Valid)
    (rep : Exchange.Represents live (project j f.owner) s) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s) (uses : Exchange.Uses live (context j f) (Pure.input f) m)
    (sep : LP.Separate live) (gas : 76115 ≤ f.gas) :
    LocalOutcomes p live j f s m 76115 := by
  have dec := h.decodeUpdate src allowed mem c
  obtain ⟨out,t,spec,effect⟩ := h.updates.run mem img native (Decidable.of_not_not free) dec rep valid sep uses
  generalize (out,t) = result at spec effect
  cases effect with
  | success _ v carry next logs done =>
    obtain ⟨cost,le,eq⟩ := enough done (by decide) gas
    exact ⟨_,_,h.localAdmission src (.inr mem) c dec env valid clean (carry clean)
      ((spec _ _).mpr rfl),⟨cost,le,eq,v,next,logs⟩⟩
  | failure done =>
    obtain ⟨cost,le,eq⟩ := enough done (by decide) gas
    rw [patch_project] at eq
    exact ⟨_,_,h.localAdmission src (.inr mem) c dec env valid clean clean
      ((spec _ _).mpr rfl),⟨rfl,cost,le,eq⟩⟩
  | staticViolation ro eq =>
    exact ⟨_,_,h.localAdmission src (.inr mem) c dec env valid clean clean
      ((spec _ _).mpr rfl),⟨rfl,ro,eq⟩⟩

/-- A local receipt has no observed calls at any gas budget and a unique
    source failure whenever it reaches REVERT. -/
theorem Checked.localCalls (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) {o : Outcome}
    (mem : m ∈ GetterReplay.methods ∨ m ∈ UpdateReplay.methods)
    (c : Chosen p (Pure.input f) (ServiceRoute.endpoint (Exchange.method m)))
    (allowed : ¬ ServiceReplay.denied p (Pure.input f))
    (img : ServiceReplay.Installed body j f)
    (free : ¬ Gate.locked j f.owner) (env : (Exchange.ambient j f).Valid)
    (rep : Exchange.Represents live (project j f.owner) s) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s) (uses : Exchange.Decodes m (Pure.input f) →
      Exchange.Uses live (context j f) (Pure.input f) m)
    (sep : LP.Separate live) (ran : run j f = some o) :
    o.observed = [] ∧ ∀ {bs}, o.exit = .reverted bs → ServiceReplay.SourceRevert p j f s o bs := by
  rcases mem with mem | mem
  · have dec := h.decodeGetter src allowed mem c
    obtain ⟨_,_,bill⟩ := h.views.run mem img.image img.native (Decidable.of_not_not free)
      dec rep valid (uses dec)
    exact ⟨ServiceReplay.noLocalCalls bill.current ran,fun stop =>
      (Bool.false_ne_true (ServiceReplay.localRevert bill.current ran stop).1).elim⟩
  have dec := h.decodeUpdate src allowed mem c
  obtain ⟨out,t,spec,effect⟩ := h.updates.run mem img.image img.native (Decidable.of_not_not free)
    dec rep valid sep (uses dec)
  generalize (out,t) = result at spec effect
  cases effect with
  | success _ _ _ _ _ bill =>
    exact ⟨ServiceReplay.noLocalCalls bill ran,fun stop =>
      (Bool.false_ne_true (ServiceReplay.localRevert bill ran stop).1).elim⟩
  | staticViolation _ eq =>
    rw [eq] at ran
    cases ran
    exact ⟨rfl,fun stop => by cases stop⟩
  | failure bill =>
    refine ⟨ServiceReplay.noLocalCalls bill ran,?_⟩
    intro bs stop
    obtain ⟨_,empty,blank⟩ := ServiceReplay.localRevert bill ran stop
    refine ⟨empty,[],[],?_,?_⟩
    · rw [blank]; exact .reads .nil
    exact h.localAdmission src (.inr mem) c dec env valid clean clean ((spec _ _).mpr rfl)

end FormalEVM.Market.Replay
