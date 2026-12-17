import FormalEVM.IR.Auto.TextExecution
import FormalEVM.IR.Auto.TextProvider
import FormalEVM.IR.Auto.Rollback
import FormalEVM.World.GateStatic

/-! Audit a completed text writer with a dynamic authority. Only an entered
    STATICCALL produces an observation. Its entire subtree may call the writer
    back, always on the ledger from before the writer's first mutation. -/
namespace FormalEVM.IR.Auto.Dynamic
open World World.Execution World.Calls
attribute [local irreducible] run QueryReceipt stack Field.get prefixCost
set_option maxRecDepth 1600

/-- Includes all descendant observations in order. The authority may itself
    revert, return malformed data, or be the caller of a nested view. -/
def StaticQuery (j : State) (f : Frame) (target : Nat) (args : Bytes)
    (o : Execution.Outcome) : Prop :=
  (o.observed = [] ∧ o.exit.success = false) ∨
  ∃ (addr : Address) (gas : Nat) (entry : State) (a : Execution.Outcome),
    let g : Frame := ⟨addr,addr,f.owner,0,args,gas,true⟩
    addr.val = target ∧ o.observed = ⟨.staticCall,g,a.exit,a.gasLeft⟩ :: a.observed ∧
    run entry g = some a ∧ Gate.Snapshot j.ledger entry g a ∧
    Watched (Gate.Snapshot j.ledger) entry (start entry g) a ∧
    (∀ b ∈ a.observed, b.frame.readOnly = true) ∧
    (o.exit.success = true → agrees f.sender a.exit = true)

variable {scope : Type} {p : TextSource scope} {l : TextLayout}
  {code : Bytes} {accepts : EVM.Input → Prop} {price fee : Nat} {meter : Writer.Meter}
  {s : DSL.State} {j : State} {f : Frame} {o : Execution.Outcome}

/-- This case split is independent of the tuple layout and writer program.
    Insufficient gas and depth refusal do not enter a child. -/
theorem QueryReceipt.audit {q : Process} {target : Address} {args : Bytes} {xs : List Nat}
    {effect : Writer.Effect} (h : QueryReceipt j q target args xs effect meter (some o))
    (owner : q.env.owner = f.owner) (sender : q.env.sender = f.sender)
    (base : q.journal.ledger = j.ledger) (empty : q.observations = []) :
    StaticQuery j f target.val args o := by
  unfold QueryReceipt at h
  split at h
  · cases h; exact .inl ⟨empty,rfl⟩
  split at h
  · unfold Gate.rejected at h
    split at h <;> cases h <;> exact .inl ⟨empty,rfl⟩
  split at h
  · contradiction
  next a ran =>
    obtain ⟨_,readonly,receipt⟩ := h
    obtain ⟨_,eq,seen,auth⟩ := receipt.total
    cases eq
    have safe := Gate.staticRun ran rfl
    have ledger : (StaticRead.entry q target).ledger = j.ledger := base
    rw [ledger] at safe
    refine .inr ⟨target,StaticRead.grant q target,StaticRead.entry q target,a,?_⟩
    dsimp only
    rw [← owner,← sender]
    refine ⟨rfl,?_,ran,safe.1,safe.2,readonly,auth⟩
    rw [seen]
    simp only [StaticRead.finish,empty,List.nil_append]
    rfl

/-- Retain the exact execution law with its layout and metering witness.
    In particular, the snapshot assertion alone does not authorize writes. -/
structure TextSource.Audit (p : TextSource scope) (s : DSL.State) (j : State)
    (f : Frame) (o : Execution.Outcome) : Prop where
  ran : run j f = some o
  exact : ∃ (live : scope) (layout : TextLayout) (accepts : EVM.Input → Prop)
      (price fee : Nat) (meter : Writer.Meter),
    p.valid s ∧ p.rep live (project j f.owner) s ∧ World.Calls.precompile f.codeAt = false ∧
    accepts (Pure.input f) ∧ p.Complete layout (j.ledger.code f.codeAt) accepts price fee meter
  query : StaticQuery j f (p.target s) (payload p.owner) o
  rollback : o.exit.success = false → Rollback.Restored j f.gas o

theorem TextSource.Audit.readOnly (h : p.Audit s j f o) :
    ∀ b ∈ o.observed, b.frame.readOnly = true := by
  rcases h.query with ⟨none,_⟩ | ⟨_,_,_,_,_,seen,_,_,_,desc,_⟩
  · simp [none]
  rw [seen]
  exact List.forall_mem_cons.mpr ⟨rfl,desc⟩

theorem TextSource.Complete.audit (cert : p.Complete l code accepts price fee meter)
    {live : scope} (valid : p.valid s) (rep : p.rep live (project j f.owner) s)
    (native : World.Calls.precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (accept : accepts (Pure.input f)) (ran : run j f = some o) :
    p.Audit s j f o := by
  refine ⟨ran,⟨live,l,accepts,price,fee,meter,valid,rep,native,accept,img.symm ▸ cert⟩,
    ?_,Rollback.ofRun ran⟩
  obtain ⟨_,_,law⟩ := cert.execution
  have step := law live s j f valid rep native img accept
  split at step
  · obtain ⟨k,bad⟩ := step
    rw [ran] at bad
    split at bad <;> cases bad <;> exact .inl ⟨rfl,rfl⟩
  obtain ⟨_,_,target,_,_,addr,q,env,pre,empty,path⟩ := step
  rw [ran] at path
  split at path
  · cases path; exact .inl ⟨rfl,rfl⟩
  have ledger : q.journal.ledger = j.ledger := by
    rw [pre]
    have same := congrArg World.Calls.Journal.ledger (patch_project j f.owner)
    exact same
  rw [← addr]
  exact path.audit (by rw [env]) (by rw [env]) ledger empty

end FormalEVM.IR.Auto.Dynamic
