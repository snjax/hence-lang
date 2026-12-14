import FormalEVM.Token.History
import FormalEVM.World.ExecutionStorage

/- Install the literal token certificate in the nested machine. Scope is
   explicit because storage collisions are not assumed impossible. -/
namespace FormalEVM.Token.External
open World World.Execution
open DSL.Examples.Token (Reachable)

def message (j : State) (f : Frame) : Token.Message :=
  ⟨Pure.input f,context j f,f.gas⟩

structure Ready (keys : Scope) (s : DSL.State) (j : State) (f : Frame) : Prop where
  native : Calls.precompile f.codeAt = false
  installed : j.ledger.code f.codeAt = code
  valid : Reachable s
  rep : Represents keys (project j f.owner) s
  covers : ∀ m, Decodes m (Pure.input f) → Token.Covers keys (Pure.input f) (context j f) m

/-- The logical state describes the owner's storage, even for DELEGATECALL.
    The certificate forbids callbacks and any changes to other accounts.
    Reverts and exceptions leave the entire child checkpoint intact. -/
structure Summary (keys : Scope) (s : DSL.State) (j : State) (f : Frame) (a : Outcome) : Prop where
  history : ∃ t, Explains code keys (message j f) (project j f.owner) s t ∧
    Reachable t ∧ Represents keys (project a.pending f.owner) t
  physical : observe j f.owner (localRun j f) = some a
  metered : a.gasLeft ≤ f.gas
  leaf : a.observed = []
  isolated : a.pending = patch j f.owner (project a.pending f.owner)
  rollback : a.exit.success = false → a.pending = j

variable {keys : Scope} {s : DSL.State} {j : State} {f : Frame} {a : Outcome}

private theorem facts (h : observe j f.owner (localRun j f) = some a) :
    a.pending = patch j f.owner (localRun j f).2 ∧ a.observed = [] ∧
    (a.exit.success = false → a.pending = j) := by
  have rb : EVM.Storage.committed (localRun j f).1 = false →
      (localRun j f).2 = project j f.owner := fun x => EVM.Storage.rollback x
  unfold observe at h
  cases result : (localRun j f).1 with
  | unsupported => rw [result] at h; contradiction
  | exception =>
    rw [result] at h
    cases h
    exact ⟨rfl,rfl,fun _ => by rw [rb (by rw [result]; rfl),patch_project]⟩
  | done rev data left =>
    rw [result] at h
    cases h
    refine ⟨rfl,rfl,?_⟩
    cases rev
    · exact fun fail => False.elim (Bool.noConfusion fail)
    · intro _
      rw [rb (by rw [result]; rfl),patch_project]

theorem Ready.exec (h : Ready keys s j f) :
    ∃ a, run j f = some a ∧ Summary keys s j f a := by
  have explained : ∃ t, Explains code keys (message j f) (project j f.owner) s t := by
    rcases certified keys (Pure.input f) (context j f) _ _ h.valid f.sender.isLt h.rep h.covers
      with ⟨bad,path⟩|⟨m,ok,only,out,t,spec,receipt⟩
    · exact ⟨_,.rejected bad path⟩
    · exact ⟨_,.decoded ok only spec receipt⟩
  obtain ⟨t, explain⟩ := explained
  have eq : localRun j f = (message j f).eval code (project j f.owner) := by
    unfold localRun; rw [h.installed]; rfl
  obtain ⟨supported, valid, rep⟩ := explain.preserves h.valid h.rep
  rw [← eq] at supported rep
  have complete : ∃ a, observe j f.owner (localRun j f) = some a := by
    unfold observe
    cases r : (localRun j f).1 with
    | unsupported => exact False.elim (supported r)
    | _ => exact ⟨_,rfl⟩
  obtain ⟨a,physical⟩ := complete
  obtain ⟨pending,leaf,rollback⟩ := facts physical
  refine ⟨a,(run_storage h.native supported).trans physical, ⟨t,explain,valid,?_⟩,
    physical,local_metered physical,leaf,?_,rollback⟩
  · rw [pending,project_patch]; exact rep
  · rw [pending,project_patch]

theorem certificate (keys : Scope) (s : DSL.State) :
    Certified machine (Ready keys s) code (Summary keys s) := by
  refine ⟨fun _ _ h => h.installed, ?_, ?_⟩
  · intro j f h
    obtain ⟨a,exec,_⟩ := h.exec
    exact ⟨a,h.installed,exec⟩
  · intro j f a h execution
    obtain ⟨b,exec,spec⟩ := h.exec
    exact Option.some.inj (exec.symm.trans execution.2) ▸ spec

theorem entered {p : Process} {t : Call}
    (h : Calls.beginCall p = .entered t) (ready : Ready keys s t.entry t.child) :
    ∃ a, Summary keys s t.entry t.child a ∧ Path p (Execution.resume t a) := by
  obtain ⟨a,exec,result⟩ := ready.exec
  exact ⟨a,result,Path.enter h exec result.metered⟩

end FormalEVM.Token.External
