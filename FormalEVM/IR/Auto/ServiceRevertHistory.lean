import FormalEVM.IR.Auto.ServiceStateHistory
import FormalEVM.IR.Auto.ServiceAttempt
import FormalEVM.IR.Auto.ServiceRefusalAt
import FormalEVM.World.LocalReceipt

/-! Recover the source reason for any completed REVERT in a history. The
    invocation's selector, static flag and observed children come from the
    receipt. A transient lock is enforced outside the source program. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run project

variable {raw : List Nat} {deps : DSL.Service.Imports} {body : EVM.Bytes}
  {p : DSL.Service.Program} {ready : EVM.Storage.State → DSL.State → Prop}
  {allowed : Domain}
  {j : State} {f : Frame} {s : DSL.State} {o : Outcome} {bs : EVM.Bytes}

/-- A read-only service can admit callbacks. Every launched query and its
    descendants must see the *entry ledger* on both entry and return. A
    depth refusal consumes an answer without creating an observation. -/
inductive SnapshotReads (j : State) (pool : Address) :
    List DSL.Service.Answer → List DSL.Service.Effect → List Observation → Prop where
  | nil : SnapshotReads j pool [] [] []
  | declined {req : DSL.Service.Invocation} {rs tr os}
      (deep : j.depth+1 > 1024) (ro : req.static false = true)
      (tail : SnapshotReads j pool rs tr os) :
      SnapshotReads j pool (.abi .reverted :: rs) (.call req (.abi .reverted) :: tr) os
  | child {entry : State} {f : Frame} {a : Outcome} {req ans rs tr os}
      (ran : run entry f = some a)
      (same : Gate.Snapshot j.ledger entry f a ∧
        Watched (Gate.Snapshot j.ledger) entry (start entry f) a)
      (matched : ServiceRouteSource.matchRead pool req ans ⟨.staticCall,f,a.exit,a.gasLeft⟩ = true)
      (tail : SnapshotReads j pool rs tr os) :
      SnapshotReads j pool (ans :: rs) (.call req ans :: tr)
        ((⟨.staticCall,f,a.exit,a.gasLeft⟩ :: a.observed) ++ os)

inductive Protection where
  | gated
  | snapshot
  deriving DecidableEq

def Protection.trace (mode : Protection) (j : State) (pool : Address) :=
  match mode with
  | .gated => ServiceAttempt.Trace pool
  | .snapshot => SnapshotReads j pool

theorem Protection.empty (mode : Protection) : mode.trace j f.owner [] [] [] := by
  cases mode
  · exact ServiceAttempt.Trace.reads .nil
  · exact SnapshotReads.nil

/-- Compute the callback policy from the same roles used by Dispatch.
    Empty calldata and unknown or incomplete selectors never select a
    read-only endpoint. A valid selector needs no argument decode here. -/
def Protection.dispatch {ρ α : Type} (rows : List ρ) (describe : ρ → DSL.Service.Endpoint)
    (select : ρ → α) (fallback : α) (f : Frame) : α :=
  if 4 ≤ f.data.length then
    let hit := rows.find? fun r => decide (Region.sig (Pure.input f) = ServiceRoute.tag (describe r))
    (hit.map select).getD fallback
  else fallback

theorem Protection.matched {ρ α : Type} {rows : List ρ} {describe : ρ → DSL.Service.Endpoint}
    (select : ρ → α) (fallback : α) {r : ρ}
    (long : 4 ≤ f.data.length) (mem : r ∈ rows)
    (hit : Region.sig (Pure.input f) = ServiceRoute.tag (describe r))
    (unique : ∀ s ∈ rows, Region.sig (Pure.input f) = ServiceRoute.tag (describe s) → s = r) :
    dispatch rows describe select fallback f = select r := by
  simp only [dispatch,ite_eq_left long]
  cases found : rows.find? (fun s => decide (Region.sig (Pure.input f) = ServiceRoute.tag (describe s))) with
  | none => exact False.elim (List.find?_eq_none.mp found r mem (decide_eq_true hit))
  | some s =>
    have matched := List.find?_some found
    cases unique s (List.mem_of_find?_eq_some found) (of_decide_eq_true matched)
    rfl

variable {mode : Protection} {policy : Frame → Protection}

/-- The DSL consumes exactly the recovered prefix of answers. It admits
    just the failed result, the effects that were attempted and no changes. -/
def SourceRevert (p : DSL.Service.Program) (j : State) (f : Frame)
    (s : DSL.State) (o : Outcome) (bs : EVM.Bytes) (mode : Protection := .gated) : Prop :=
  let d := snapshot (start j f)
  let key := ServiceRoute.route p (Pure.input f)
  bs = [] ∧ ∃ rs tr, mode.trace j f.owner rs tr o.observed ∧
    ∀ suffix out t, p.admits key.1 (frameEnv d) (frameArgs d f.readOnly s key.2)
      (rs ++ suffix) out t ↔ suffix = [] ∧ out = ⟨.failure .empty,tr⟩ ∧ t = s

theorem SourceRevert.blocked (h : SourceRevert p j f s o bs .gated) :
    ∀ obs ∈ o.observed, Gate.Blocked f.owner obs := by
  obtain ⟨_,_,_,trace,_⟩ := h
  exact ServiceAttempt.Trace.blocked trace

/-- One observable callback guarantee for successful and reverted calls.
    A gated invocation rejects nested entries. An unlocked read must see a
    single ledger throughout the observed tree. -/
def Protection.holds (policy : Protection) (j : State) (pool : Address)
    (os : List Observation) : Prop :=
  match policy with
  | .gated => ∀ v ∈ os, Gate.Blocked pool v
  | .snapshot => ∃ rs tr, SnapshotReads j pool rs tr os

theorem Protection.noCalls (mode : Protection) (j : State) (pool : Address) :
    mode.holds j pool [] := by
  cases mode
  · exact fun v mem => (List.not_mem_nil mem).elim
  · exact ⟨[],[],.nil⟩

theorem noLocalCalls {cap rev data st} (bill : LocalReceipt j f cap rev data st)
    (ran : run j f = some o) : o.observed = [] := by
  obtain ⟨_,_,_,_,eq⟩ := bill
  rw [ran] at eq
  split at eq <;> cases Option.some.inj eq <;> rfl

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

theorem RejectedAt.sourceRevert (rejected : RejectedAt p j f s)
    (env : (frameEnv (snapshot (start j f))).Valid) (clean : DSL.Ambient.Clean s)
    (inv : p.base.contract.invariant ((frameEnv (snapshot (start j f))).inject s))
    (ran : run j f = some o) (stop : o.exit = .reverted bs) : SourceRevert p j f s o bs mode := by
  obtain ⟨⟨_,eq⟩,model⟩ := rejected
  rw [ran] at eq
  split at eq <;> cases Option.some.inj eq <;> cases stop
  exact ⟨rfl,[],[],mode.empty (f:=f),fun suffix => (model suffix).2 env clean inv⟩

theorem Rejected.sourceRevert (rejected : Rejected p j f)
    (env : (frameEnv (snapshot (start j f))).Valid) (clean : DSL.Ambient.Clean s)
    (inv : p.base.contract.invariant ((frameEnv (snapshot (start j f))).inject s))
    (ran : run j f = some o) (stop : o.exit = .reverted bs) : SourceRevert p j f s o bs mode := by
  exact (rejected.atState s).sourceRevert env clean inv ran stop

def Classified (p : DSL.Service.Program) (j : State) (f : Frame)
    (s : DSL.State) (o : Outcome) (bs : EVM.Bytes) (mode : Protection := .gated) : Prop :=
  (Gate.locked j f.owner ∧ o = Gate.refusal j f.gas) ∨
  (¬ Gate.locked j f.owner ∧ SourceRevert p j f s o bs mode)

def RevertRule (body : EVM.Bytes) (p : DSL.Service.Program) (allowed : Domain)
    (ready : EVM.Storage.State → DSL.State → Prop) (policy : Frame → Protection) : Prop :=
  ∀ {j f s o bs}, Installed body j f → allowed j f → ready (project j f.owner) s →
    run j f = some o → o.exit = .reverted bs → Classified p j f s o bs (policy f)

theorem Safety.revertRule (safe : Safety raw deps body) (src : DSL.Service.Translation raw deps p)
    (pre : ∀ {j f s}, allowed j f → ready (project j f.owner) s →
      let a := frameEnv (snapshot (start j f))
      a.Valid ∧ DSL.Ambient.Clean s ∧ p.base.contract.invariant (a.inject s))
    (entered : ∀ {j f s o bs}, Installed body j f → allowed j f → ready (project j f.owner) s →
      run j f = some o → o.exit = .reverted bs →
      ¬ Gate.locked j f.owner → ¬ denied p (Pure.input f) → SourceRevert p j f s o bs (policy f)) :
    RevertRule body p allowed ready policy := by
  intro j f s o bs img fit st ran stop
  by_cases lock : Gate.locked j f.owner
  · exact .inl ⟨lock,Option.some.inj (ran.symm.trans (safe.locked img.image img.native lock))⟩
  refine .inr ⟨lock,?_⟩
  by_cases bad : denied p (Pure.input f)
  · obtain ⟨env,clean,inv⟩ := pre fit st
    exact (safe.abi src img.image img.native bad).sourceRevert env clean inv ran stop
  exact entered img fit st ran stop lock bad

def ClassifiedAt (p : DSL.Service.Program) (ready : EVM.Storage.State → DSL.State → Prop)
    (q : RecordedCall) (bs : EVM.Bytes) (mode : Protection := .gated) : Prop :=
  ∃ a, ready q.before a ∧ Classified p q.entry q.frame a q.receipt bs mode ∧
      Rollback.Restored q.entry q.frame.gas q.receipt ∧ ready q.atExit a

theorem ClassifiedAt.protected {q : RecordedCall} (h : ClassifiedAt p ready q bs mode) :
    mode.holds q.entry q.frame.owner q.receipt.observed := by
  obtain ⟨_,_,why,_⟩ := h
  rcases why with ⟨_,eq⟩ | ⟨_,failure⟩
  · rw [eq,Gate.refusal_empty]
    exact mode.noCalls _ _
  cases mode
  · exact failure.blocked
  · obtain ⟨_,rs,tr,seen,_⟩ := failure
    exact ⟨rs,tr,seen⟩

/-- Extract the checked prestate and actual receipt without any condition
    on the exit, including when an outer call discarded its changes. -/
theorem Audit.entryAt {step : Relation DSL.State} {owner : Address} {qs : List RecordedCall}
    {initial last : EVM.Storage.State} {t : DSL.State} {q : RecordedCall}
    (audit : Audit p ready step s qs t) (record : Recorded body owner allowed initial qs last)
    (mem : q ∈ qs) :
    ∃ a b, Installed body q.entry q.frame ∧ allowed q.entry q.frame ∧ ready q.before a ∧
      run q.entry q.frame = some q.receipt ∧ Transition p step q.entry q.frame a q.receipt b ∧
      ready q.atExit b := by
  induction audit generalizing initial with
  | nil => simp at mem
  | cons pre ran transition post _ ih =>
    cases record with
    | cons _ img fit _ _ tail =>
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨_,_,img,fit,pre,ran,transition,post⟩
      exact ih tail rest

/-- Bind the rule to the actual prestate of an arbitrary recorded call,
    including an invocation whose enclosing transaction was discarded. -/
theorem Audit.revertAt {step : Relation DSL.State} {owner : Address} {qs : List RecordedCall}
    {initial last : EVM.Storage.State} {t : DSL.State} {q : RecordedCall}
    (audit : Audit p ready step s qs t) (record : Recorded body owner allowed initial qs last)
    (rule : RevertRule body p allowed ready policy)
    (mem : q ∈ qs) (stop : q.receipt.exit = .reverted bs) :
    ClassifiedAt p ready q bs (policy q.frame) := by
  obtain ⟨_,_,img,fit,pre,ran,transition,post⟩ := audit.entryAt record mem
  rcases transition.2 with ⟨_,rollback,rfl⟩ | ⟨ok,_⟩
  · exact ⟨_,pre,rule img fit pre ran stop,rollback,post⟩
  · rw [stop] at ok; contradiction

open EVM.Deployment

/-- Starting from the deployed storage, no extra invariant witness or
    selector or successful decoding assumption is needed for any receipt. -/
def RevertHistory (body : EVM.Bytes) (p : DSL.Service.Program) (allowed : Domain)
    (ready : EVM.Storage.State → DSL.State → Prop) (policy : Frame → Protection) : Prop :=
  ∀ {owner : Address} {qs : List RecordedCall} {access : AccessList} {last q bs},
    Recorded body owner allowed (initial owner.val access) qs last →
    q ∈ qs → q.receipt.exit = .reverted bs → ClassifiedAt p ready q bs (policy q.frame)

theorem FromCreation.reverts {boot base total} {step : Relation DSL.State}
    (deployed : FromCreation boot body base total p allowed ready step s)
    (rule : RevertRule body p allowed ready policy) :
    RevertHistory body p allowed ready policy := by
  intro owner qs access last q bs record mem stop
  -- Deployment establishes the same initial storage for every sender
  -- and every sufficient budget. These parameters do not enter Recorded.
  obtain ⟨_,audit,_⟩ := (deployed 0 owner _ access (Nat.le_refl _)).2.2 record
  exact audit.revertAt record rule mem stop

/-- A single frame-derived policy for every successful or reverted call.
    AllOutcomes below also handles exceptional halts for checked roles. -/
def ProtectedHistory (body : EVM.Bytes) (allowed : Domain) (policy : Frame → Protection) : Prop :=
  ∀ {owner : Address} {qs : List RecordedCall} {access : AccessList} {last q},
    Recorded body owner allowed (initial owner.val access) qs last →
    q ∈ qs → (q.receipt.exit.success = true ∨ ∃ bs, q.receipt.exit = .reverted bs) →
    (policy q.frame).holds q.entry q.frame.owner q.receipt.observed

theorem FromCreation.protected {boot base total} {step : Relation DSL.State}
    (deployed : FromCreation boot body base total p allowed ready step s)
    (success : ∀ {j f a o b}, step j f a o b → (policy f).holds j f.owner o.observed)
    (failure : RevertHistory body p allowed ready policy) :
    ProtectedHistory body allowed policy := by
  intro owner qs access last q record mem status
  rcases status with ok | ⟨bs,stop⟩
  · obtain ⟨_,audit,_⟩ := (deployed 0 owner _ access (Nat.le_refl _)).2.2 record
    obtain ⟨_,_,_,done,_⟩ := audit.successfulAt mem ok
    exact success done
  · exact (failure record mem stop).protected

/-- For checked selectors, locked entry and source-invalid calls the
    observation guarantee does not depend on gas, exit or rollback. -/
def AllOutcomes (body : EVM.Bytes) (p : DSL.Service.Program) (allowed : Domain)
    (policy : Frame → Protection) (covered : Frame → Bool) : Prop :=
  ∀ {owner : Address} {qs : List RecordedCall} {access : AccessList} {last q},
    Recorded body owner allowed (initial owner.val access) qs last →
    q ∈ qs → (Gate.locked q.entry q.frame.owner ∨ denied p (Pure.input q.frame) ∨ covered q.frame) →
    (policy q.frame).holds q.entry q.frame.owner q.receipt.observed

theorem FromCreation.allOutcomes {boot base total} {step : Relation DSL.State} {covered : Frame → Bool}
    (deployed : FromCreation boot body base total p allowed ready step s)
    (safe : Safety raw deps body) (src : DSL.Service.Translation raw deps p)
    (entered : ∀ {j f s o}, Installed body j f → allowed j f → ready (project j f.owner) s →
      run j f = some o → ¬ Gate.locked j f.owner → ¬ denied p (Pure.input f) → covered f →
        (policy f).holds j f.owner o.observed) :
    AllOutcomes body p allowed policy covered := by
  intro owner qs access last q record mem scope
  obtain ⟨_,audit,_⟩ := (deployed 0 owner _ access (Nat.le_refl _)).2.2 record
  obtain ⟨_,_,img,fit,pre,ran,_⟩ := audit.entryAt record mem
  by_cases lock : Gate.locked q.entry q.frame.owner
  · rw [Option.some.inj (ran.symm.trans (safe.locked img.image img.native lock)),Gate.refusal_empty]
    exact Protection.noCalls _ _ _
  by_cases bad : denied p (Pure.input q.frame)
  · obtain ⟨_,eq⟩ := (safe.abi src img.image img.native bad).1
    rw [eq] at ran
    split at ran <;> rw [← Option.some.inj ran] <;> exact Protection.noCalls _ _ _
  exact entered img fit pre ran lock bad ((scope.resolve_left lock).resolve_left bad)

end FormalEVM.IR.Auto.ServiceReplay
