import FormalEVM.IR.Auto.ServiceRefusal
import FormalEVM.IR.Auto.ServiceInstall
import FormalEVM.IR.Auto.Success

/-! Lift the success rules for a service to all finite, completed histories.
    Only the owner's persistent slots cross the boundary between frames.
    Balance, calldata, sender, warm slots and the external world may vary.
    A discarded successful attempt must satisfy the same postcondition. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run project

structure RecordedCall where
  entry : State
  frame : Frame
  receipt : Outcome
  keep : Bool

def RecordedCall.before (q : RecordedCall) := project q.entry q.frame.owner
def RecordedCall.atExit (q : RecordedCall) := project q.receipt.pending q.frame.owner
def RecordedCall.after (q : RecordedCall) :=
  project (if q.keep then q.receipt.finish q.entry else q.entry) q.frame.owner

abbrev Domain := State → Frame → Prop
abbrev Relation (α : Type) := State → Frame → α → Outcome → α → Prop

structure Installed (body : EVM.Bytes) (j : State) (f : Frame) : Prop where
  direct : f.codeAt = f.owner
  image : j.ledger.code f.codeAt = body
  native : Calls.precompile f.codeAt = false

inductive Recorded (body : EVM.Bytes) (owner : Address) (allowed : Domain) :
    EVM.Storage.State → List RecordedCall → EVM.Storage.State → Prop where
  | nil {st} : Recorded body owner allowed st [] st
  | cons {st : EVM.Storage.State} {q : RecordedCall} {qs last} :
      q.frame.owner = owner → Installed body q.entry q.frame → allowed q.entry q.frame →
      q.before.current = st.current → run q.entry q.frame = some q.receipt →
      Recorded body owner allowed q.after qs last → Recorded body owner allowed st (q::qs) last

variable {α : Type} {raw : List Nat} {deps : DSL.Service.Imports} {body boot : EVM.Bytes}
  {p : DSL.Service.Program} {ready : EVM.Storage.State → α → Prop} {step : Relation α}
  {allowed : Domain} {owner : Address} {qs : List RecordedCall} {st last : EVM.Storage.State}
  {s : α}

def Transition (p : DSL.Service.Program) (step : Relation α) (j : State) (f : Frame)
    (s : α) (o : Outcome) (t : α) : Prop :=
  Watched Rollback.OnFailure j (start j f) o ∧
  ((o.exit.success = false ∧ Rollback.Restored j f.gas o ∧ t = s) ∨
   (o.exit.success = true ∧ ¬Gate.locked j f.owner ∧ ¬denied p (Pure.input f) ∧ step j f s o t))

inductive Audit (p : DSL.Service.Program) (ready : EVM.Storage.State → α → Prop)
    (step : Relation α) : α → List RecordedCall → α → Prop where
  | nil {s : α} : Audit p ready step s [] s
  | cons {s t z : α} {q : RecordedCall} {qs : List RecordedCall} :
      ready q.before s → run q.entry q.frame = some q.receipt →
      Transition p step q.entry q.frame s q.receipt t → ready q.atExit t →
      Audit p ready step (if q.keep then t else s) qs z → Audit p ready step s (q::qs) z

/-- Select any successful receipt from a checked history, including a
    successful child whose parent subsequently discarded its updates. -/
theorem Audit.successfulAt {t : α} {q : RecordedCall}
    (audit : Audit p ready step s qs t) (mem : q ∈ qs) (ok : q.receipt.exit.success = true) :
    ∃ a b, ready q.before a ∧ step q.entry q.frame a q.receipt b ∧ ready q.atExit b := by
  induction audit with
  | nil => simp at mem
  | cons pre _ transition post _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · rcases transition.2 with ⟨fail,_⟩ | ⟨_,_,_,applied⟩
      · simp [fail] at ok
      · exact ⟨_,_,pre,applied,post⟩
    · exact ih rest

def SuccessRule (body : EVM.Bytes) (p : DSL.Service.Program) (allowed : Domain)
    (ready : EVM.Storage.State → α → Prop) (step : Relation α) : Prop :=
  ∀ {j f s o}, Installed body j f → allowed j f → ready (project j f.owner) s →
    run j f = some o → o.exit.success = true → ¬Gate.locked j f.owner →
    ¬denied p (Pure.input f) → ∃ t, step j f s o t ∧ ready (project o.pending f.owner) t

theorem Safety.transition (safe : Safety raw deps body) (src : DSL.Service.Translation raw deps p)
    (rule : SuccessRule body p allowed ready step) {j f o}
    (img : Installed body j f) (fit : allowed j f) (rep : ready (project j f.owner) s)
    (ran : run j f = some o) :
    ∃ t, Transition p step j f s o t ∧ ready (project o.pending f.owner) t ∧ o.finish j = o.pending := by
  obtain ⟨failure,watch⟩ := safe.rollback img.image ran
  cases ok : o.exit.success with
  | false =>
    have rest := failure ok
    refine ⟨s,⟨watch,.inl ⟨ok,rest,rfl⟩⟩,?_,?_⟩
    · rw [rest.pending]; exact rep
    · exact (o.rollback j ok).trans rest.pending.symm
  | true =>
    have free : ¬Gate.locked j f.owner := by
      intro busy
      have eq := safe.locked img.image img.native busy
      rw [eq] at ran
      exact impossibleExit ran ok (Gate.refusal_failed _ _)
    have admitted : ¬denied p (Pure.input f) := by
      intro bad
      obtain ⟨_,eq⟩ := (safe.abi src img.image img.native bad).1
      rw [eq] at ran
      split at ran <;> exact impossibleExit ran ok rfl
    obtain ⟨t,effect,rep'⟩ := rule img fit rep ran ok free admitted
    exact ⟨t,⟨watch,.inr ⟨ok,free,admitted,effect⟩⟩,rep',by simp [Attempt.finish,ok]⟩

theorem Safety.history (safe : Safety raw deps body) (src : DSL.Service.Translation raw deps p)
    (rule : SuccessRule body p allowed ready step)
    (same : ∀ {a b : EVM.Storage.State} {z}, ready a z → b.current = a.current → ready b z)
    (initial : ready st s) (trace : Recorded body owner allowed st qs last) :
    ∃ t, Audit p ready step s qs t ∧ ready last t := by
  induction trace generalizing s with
  | nil => exact ⟨s,.nil,initial⟩
  | @cons st q qs last _ img fit slots ran _ ih =>
    have before := same (b := q.before) initial slots
    obtain ⟨t,effect,post,finish⟩ := safe.transition src rule img fit before ran
    have carry : ready q.after (if q.keep then t else s) := by
      unfold RecordedCall.after
      rw [finish]
      split
      · exact post
      · exact before
    obtain ⟨z,audit,final⟩ := ih carry
    exact ⟨z,.cons before ran effect post audit,final⟩

open EVM.Deployment

def FromCreation (boot body : EVM.Bytes) (base total : Nat) (p : DSL.Service.Program)
    (allowed : Domain) (ready : EVM.Storage.State → α → Prop) (step : Relation α) (empty : α) :=
  ∀ (sender : Nat) (owner : Address) (gas : Nat) (access : AccessList),
    max base total + accessFee access ≤ gas →
    EVM.Deployment.run boot sender owner.val 0 gas access =
      .created body (initial owner.val access) (total + accessFee access) ∧
    ready (initial owner.val access) empty ∧
    ∀ {qs last}, Recorded body owner allowed (initial owner.val access) qs last →
      ∃ t, Audit p ready step empty qs t ∧ ready last t

theorem Safety.fromCreation {base total : Nat} (safe : Safety raw deps body)
    (creation : Installation boot body base total) (src : DSL.Service.Translation raw deps p)
    (rule : SuccessRule body p allowed ready step)
    (same : ∀ {a b : EVM.Storage.State} {z}, ready a z → b.current = a.current → ready b z)
    (blank : ∀ addr access, ready (initial addr access) s) :
    FromCreation boot body base total p allowed ready step s := by
  intro sender owner gas access enough
  refine ⟨?_,blank _ _,fun trace => safe.history src rule same (blank _ _) trace⟩
  rw [creation sender owner.val 0 gas access,ite_eq_left rfl]
  unfold install
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

end FormalEVM.IR.Auto.ServiceReplay
