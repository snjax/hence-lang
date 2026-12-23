import Hence.World.ExecutionCall

namespace Hence.World.Execution
open Calls

variable {j : State} {f : Frame} {p : Process} {a : Outcome} {t : Call}
  [H : EVM.Hash]

/-- Storage.run already returns its entry state on revert or exception.
    Patch exactly that state, including global logs and the refund counter. -/
def observe (j : State) (owner : Address) (out : EVM.Storage.Outcome) : Option Outcome :=
  Pure.observed (patch j owner out.2) out.1

private def lift (j : State) (f : Frame) (gas : Nat) (cpu : EVM.Frame)
    (s : EVM.Storage.State) : Process :=
  {env := {f with gas}, cpu, journal := patch j f.owner s}

def localRun (j : State) (f : Frame) :=
  EVM.Storage.run (j.ledger.code f.codeAt) (Pure.input f) (context j f)
    f.gas (project j f.owner)

private theorem drive_storage {gas : Nat} {cpu : EVM.Frame} {s : EVM.Storage.State}
    {fuel : Nat}
    (h : (EVM.Storage.drive (j.ledger.code f.codeAt) (Pure.input f) (context j f)
      (project j f.owner) fuel gas cpu s).1 ≠ .unsupported) :
    drive j fuel (lift j f gas cpu s) =
      observe j f.owner (EVM.Storage.drive (j.ledger.code f.codeAt) (Pure.input f) (context j f)
        (project j f.owner) fuel gas cpu s) := by
  induction fuel generalizing gas cpu s with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    rw [EVM.Storage.drive] at h ⊢
    rw [drive,step]
    have proj : project (lift j f gas cpu s).journal (lift j f gas cpu s).env.owner = s :=
      project_patch _ _ _
    rw [proj]
    cases act : EVM.Storage.step (j.ledger.code f.codeAt) (Pure.input f) (context j f) cpu s <;>
      rw [act] at h <;> simp only at h ⊢
    all_goals
      have localStep : EVM.Storage.step (image (lift j f gas cpu s)) (Pure.input (lift j f gas cpu s).env)
          (context (lift j f gas cpu s).journal (lift j f gas cpu s).env)
          (lift j f gas cpu s).cpu s = _ := act
      rw [localStep]
      dsimp only
    case unsupported => contradiction
    case exception => simp [lift,observe,close,Pure.observed,Exit.success]
    case halt g rev d =>
      cases rev <;> by_cases low : gas < g <;>
        simp [lift,low,observe,close,Pure.observed,Exit.success]
    case next g guard b next =>
      rw [advance]
      simp only [lift,patch_patch]
      by_cases low : gas < g ∨ gas < guard ∨ b.stack.length > 1024
      · simp [low,observe,close,Pure.observed,Exit.success]
      · rw [ite_eq_right low] at h
        simp only [ite_eq_right low]
        exact ih h

/-- Resume after a non-local prefix that left the journal untouched. -/
theorem eval_storage_at {cpu : EVM.Frame} {gas : Nat} {out : EVM.Storage.Outcome}
    (path : EVM.Storage.drive (j.ledger.code f.codeAt) (Pure.input f) (context j f)
      (project j f.owner) (gas+1) gas cpu (project j f.owner) = out)
    (supported : out.1 ≠ .unsupported) :
    eval j {env := {f with gas},cpu,journal := j} = observe j f.owner out := by
  subst out
  simpa only [eval,lift,patch_project] using drive_storage (j := j) (f := f) supported

theorem run_storage (native : precompile f.codeAt = false)
    (supported : (localRun j f).1 ≠ .unsupported) :
    run j f = observe j f.owner (localRun j f) := by
  rw [run, native]
  unfold localRun EVM.Storage.run at *
  simpa only [lift, start, patch_project, Bool.false_eq_true, ↓reduceIte] using
    drive_storage (f := f) (j := j) supported

private theorem storage_metered {fuel gas : Nat} {cpu : EVM.Frame} {s entry : EVM.Storage.State}
    {code i e owner}
    (observed : observe j owner (EVM.Storage.drive code i e entry fuel gas cpu s) = some a) :
    a.gasLeft ≤ gas := by
  induction fuel generalizing gas cpu s with
  | zero => contradiction
  | succ n ih =>
    rw [EVM.Storage.drive] at observed
    cases act : EVM.Storage.step code i e cpu s <;> rw [act] at observed <;> simp only at observed
    case unsupported => contradiction
    case exception => cases observed; exact Nat.zero_le _
    case halt =>
      split at observed
      · cases observed; exact Nat.zero_le _
      · cases observed; exact Nat.sub_le _ _
    case next =>
      split at observed
      · cases observed; exact Nat.zero_le _
      · exact Nat.le_trans (ih observed) (Nat.sub_le _ _)

theorem local_metered (h : observe j f.owner (localRun j f) = some a) : a.gasLeft ≤ f.gas :=
  storage_metered h

theorem of_storage {out : EVM.Storage.Outcome} (native : precompile f.codeAt = false)
    (body : localRun j f = out) (result : observe j f.owner out = some a) :
    run j f = some a ∧ a.gasLeft ≤ f.gas := by
  subst out
  have supported : (localRun j f).1 ≠ .unsupported := by
    intro absent
    unfold observe at result
    rw [absent] at result
    contradiction
  exact ⟨(run_storage native supported).trans result, local_metered result⟩

/-- Any complete storage-machine child certificate suffices. Gas returned
    to the parent and the absence of further calls are both derived. -/
theorem Path.enterStorage {out : EVM.Storage.Outcome}
    (h : beginCall p = .entered t) (native : precompile t.child.codeAt = false)
    (body : localRun t.entry t.child = out)
    (result : observe t.entry t.child.owner out = some a) : Path p (resume t a) := by
  obtain ⟨done,metered⟩ := of_storage native body result
  exact Path.enter h done metered

theorem run_pure {code : Bytes} {quote : EVM.Input → EVM.Bill}
    (native : precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = code)
    (body : ∀ i gas, EVM.run code i gas = (quote i).settle gas) :
    run j f = some (Pure.expected (quote (Pure.input f)) j f.gas) := by
  have covered : EVM.run code (Pure.input f) f.gas ≠ .unsupported := by
    rw [body,EVM.Bill.settle]
    split <;> simp
  refine (of_storage native (out := (EVM.run code (Pure.input f) f.gas,project j f.owner)) ?_ ?_).1
  · unfold localRun
    rw [installed,EVM.Storage.run_ofPure covered]
  · simp only [observe,patch_project,body,Pure.observe_settle]

end Hence.World.Execution
