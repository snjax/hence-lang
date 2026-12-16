import FormalEVM.IR.Auto.ServiceStateHistory
import FormalEVM.IR.Auto.ServiceAttempt
import FormalEVM.World.LocalReceipt

/-! Recover the source reason for any selected REVERT in a history. The
    invocation's selector, static flag and observed children come from the
    receipt. A transient lock is enforced outside the source program. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run project

variable {raw : List Nat} {deps : DSL.Service.Imports} {body : EVM.Bytes}
  {p : DSL.Service.Program} {ready : EVM.Storage.State → DSL.State → Prop}
  {allowed : Domain} {scope : Frame → Prop}
  {j : State} {f : Frame} {s : DSL.State} {o : Outcome} {bs : EVM.Bytes}

/-- The DSL consumes exactly the recovered prefix of answers. It admits
    just the failed result, the effects that were attempted and no changes. -/
def SourceRevert (p : DSL.Service.Program) (j : State) (f : Frame)
    (s : DSL.State) (o : Outcome) (bs : EVM.Bytes) : Prop :=
  let d := snapshot (start j f)
  let key := ServiceRoute.route p (Pure.input f)
  bs = [] ∧ ∃ rs tr, ServiceAttempt.Trace f.owner rs tr o.observed ∧
    ∀ suffix out t, p.admits key.1 (frameEnv d) (frameArgs d f.readOnly s key.2)
      (rs ++ suffix) out t ↔ suffix = [] ∧ out = ⟨.failure .empty,tr⟩ ∧ t = s

theorem SourceRevert.blocked (h : SourceRevert p j f s o bs) :
    ∀ obs ∈ o.observed, Gate.Blocked f.owner obs := by
  obtain ⟨_,_,_,trace,_⟩ := h
  exact trace.blocked

/-- A completed local REVERT identifies the branch of its metered receipt.
    A low budget can only produce an exceptional exit. -/
theorem localRevert {cap rev data st} (bill : LocalReceipt j f cap rev data st)
    (ran : run j f = some o) (stop : o.exit = .reverted bs) :
    rev = true ∧ bs = data ∧ o.observed = [] := by
  obtain ⟨_,_,_,_,eq⟩ := bill
  rw [ran] at eq
  split at eq <;> cases Option.some.inj eq
  · cases stop
  cases rev <;> cases stop
  exact ⟨rfl,rfl,rfl⟩

theorem Rejected.sourceRevert (rejected : Rejected p j f)
    (env : (frameEnv (snapshot (start j f))).Valid) (clean : DSL.Ambient.Clean s)
    (inv : p.base.contract.invariant ((frameEnv (snapshot (start j f))).inject s))
    (ran : run j f = some o) (stop : o.exit = .reverted bs) : SourceRevert p j f s o bs := by
  obtain ⟨⟨_,eq⟩,model⟩ := rejected
  rw [ran] at eq
  split at eq <;> cases Option.some.inj eq <;> cases stop
  exact ⟨rfl,[],[],.reads .nil,fun suffix => (model s suffix).2 env clean inv⟩

def Classified (p : DSL.Service.Program) (j : State) (f : Frame)
    (s : DSL.State) (o : Outcome) (bs : EVM.Bytes) : Prop :=
  (Gate.locked j f.owner ∧ o = Gate.refusal j f.gas) ∨
  (¬ Gate.locked j f.owner ∧ SourceRevert p j f s o bs)

def RevertRule (body : EVM.Bytes) (p : DSL.Service.Program) (allowed : Domain)
    (ready : EVM.Storage.State → DSL.State → Prop) (scope : Frame → Prop) : Prop :=
  ∀ {j f s o bs}, Installed body j f → allowed j f → ready (project j f.owner) s →
    scope f → run j f = some o → o.exit = .reverted bs → Classified p j f s o bs

theorem Safety.revertRule (safe : Safety raw deps body) (src : DSL.Service.Translation raw deps p)
    (pre : ∀ {j f s}, allowed j f → ready (project j f.owner) s →
      let a := frameEnv (snapshot (start j f))
      a.Valid ∧ DSL.Ambient.Clean s ∧ p.base.contract.invariant (a.inject s))
    (entered : ∀ {j f s o bs}, Installed body j f → allowed j f → ready (project j f.owner) s →
      scope f → run j f = some o → o.exit = .reverted bs →
      ¬ Gate.locked j f.owner → ¬ denied p (Pure.input f) → SourceRevert p j f s o bs) :
    RevertRule body p allowed ready scope := by
  intro j f s o bs img fit st sel ran stop
  by_cases lock : Gate.locked j f.owner
  · exact .inl ⟨lock,Option.some.inj (ran.symm.trans (safe.locked img.image img.native lock))⟩
  refine .inr ⟨lock,?_⟩
  by_cases bad : denied p (Pure.input f)
  · obtain ⟨env,clean,inv⟩ := pre fit st
    exact (safe.abi src img.image img.native bad).sourceRevert env clean inv ran stop
  exact entered img fit st sel ran stop lock bad

def ClassifiedAt (p : DSL.Service.Program) (ready : EVM.Storage.State → DSL.State → Prop)
    (q : RecordedCall) (bs : EVM.Bytes) : Prop :=
  ∃ a, ready q.before a ∧ Classified p q.entry q.frame a q.receipt bs ∧
      Rollback.Restored q.entry q.frame.gas q.receipt ∧ ready q.atExit a

/-- Bind the rule to the actual prestate of an arbitrary recorded call,
    including an invocation whose enclosing transaction was discarded. -/
theorem Audit.revertAt {step : Relation DSL.State} {owner : Address} {qs : List RecordedCall}
    {initial last : EVM.Storage.State} {t : DSL.State} {q : RecordedCall}
    (audit : Audit p ready step s qs t) (record : Recorded body owner allowed initial qs last)
    (rule : RevertRule body p allowed ready scope)
    (mem : q ∈ qs) (sel : scope q.frame) (stop : q.receipt.exit = .reverted bs) :
    ClassifiedAt p ready q bs := by
  induction audit generalizing initial with
  | nil => simp at mem
  | cons pre ran transition post _ ih =>
    cases record with
    | cons _ img fit _ _ tail =>
      rcases List.mem_cons.mp mem with rfl | rest
      · rcases transition.2 with ⟨_,rollback,rfl⟩ | ⟨ok,_⟩
        · exact ⟨_,pre,rule img fit pre sel ran stop,rollback,post⟩
        · rw [stop] at ok; contradiction
      exact ih tail rest

open EVM.Deployment

/-- Starting from the deployed storage, no extra invariant witness or
    successful decoding assumption is needed for a selected receipt. -/
def RevertHistory (body : EVM.Bytes) (p : DSL.Service.Program) (allowed : Domain)
    (ready : EVM.Storage.State → DSL.State → Prop) (scope : Frame → Prop) : Prop :=
  ∀ {owner : Address} {qs : List RecordedCall} {access : AccessList} {last q bs},
    Recorded body owner allowed (initial owner.val access) qs last →
    q ∈ qs → scope q.frame → q.receipt.exit = .reverted bs → ClassifiedAt p ready q bs

theorem FromCreation.reverts {boot base total} {step : Relation DSL.State}
    (deployed : FromCreation boot body base total p allowed ready step s)
    (rule : RevertRule body p allowed ready scope) :
    RevertHistory body p allowed ready scope := by
  intro owner qs access last q bs record mem sel stop
  -- Deployment establishes the same initial storage for every sender
  -- and every sufficient budget. These parameters do not enter Recorded.
  obtain ⟨_,audit,_⟩ := (deployed 0 owner _ access (Nat.le_refl _)).2.2 record
  exact audit.revertAt record rule mem sel stop

end FormalEVM.IR.Auto.ServiceReplay
