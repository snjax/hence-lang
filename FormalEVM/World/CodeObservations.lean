import FormalEVM.World.CodeNetwork
import FormalEVM.World.CodeLocal
import FormalEVM.World.Metered

/-! Recover coverage of the *reached* network from a receipt. A receipt
    records the frames on reverted and exceptional paths too. The step to
    an entered child needs the actual execution, not a conjectured log. -/
namespace FormalEVM.World.Execution.Coverage
open Calls

variable {j : State} {f : Frame} {root p : Process} {a : Outcome} {P : Inspection}

/-- A finite prefix of the same deterministic evaluation must leave the
    corresponding remainder of its execution tree. -/
theorem Reached.suffix (h : Reached root p) (tree : Watched P j root a) :
    Watched P j p a := by
  induction h with
  | start => exact tree
  | next _ move ih =>
    cases ih with
    | next op rest => rw [move] at op; cases op; exact rest
    | halt op | enter op => rw [move] at op; contradiction
  | returned _ move ran ih =>
    cases ih with
    | next op | halt op => rw [move] at op; contradiction
    | enter op executed _ _ rest =>
      rw [move] at op
      cases op
      cases executed.eq_of_run ran
      exact rest

private theorem silent {code : Bytes} (checked : localOnly code = true)
    (image : j.ledger.code f.codeAt = code) (tree : Watched P j p a)
    (atPC : Reached (start j f) p) : a.observed = p.observations := by
  induction tree with
  | halt => rfl
  | next move _ ih => exact (ih image (.next atPC move)).trans (historyNext move)
  | enter move => exact False.elim (noChild checked image atPC move)

theorem local_quiet {code : Bytes} (checked : localOnly code = true)
    (image : j.ledger.code f.codeAt = code) (actual : run j f = some a) :
    a.observed = [] :=
  silent checked image
    (watchRun (protect := fun _ _ _ => True) (fun _ _ => trivial) rfl actual).2.1 .start

/-- The caller may obtain a receipt independently of the network validator,
    e.g. via a selector-restricted proof. Support of *all* instruction
    boundaries of each reached image is an additional, separate check. -/
theorem Network.of_observed (actual : run j f = some a)
    (root : accepts (j.ledger.code f.codeAt) = true)
    (covered : ∀ x ∈ a.observed, accepts (j.ledger.code x.frame.codeAt) = true) :
    Network j f := by
  intro k g node
  rw [node.images]
  suffices accepts (j.ledger.code g.codeAt) = true ∧ precompile g.codeAt = false ∧
      ∃ b, Watched Executed k (start k g) b ∧
        ∀ x ∈ b.observed, x ∈ a.observed from ⟨this.1,this.2.1⟩
  induction node with
  | root =>
    have ⟨executed,tree,_⟩ := watchRun (protect := Executed) (fun _ h => h) rfl actual
    exact ⟨root,executed.supported,a,tree,fun _ h => h⟩
  | @enter _ _ _ t _ atPC move ih =>
    obtain ⟨_,_,b,tree,mem⟩ := ih
    cases atPC.suffix tree with
    | next op | halt op => rw [move] at op; contradiction
    | @enter _ _ _ _ c op executed _ child tail =>
      rw [move] at op
      cases op
      obtain ⟨_,seen,_⟩ := tail.observations
      rw [seen] at mem
      have sub : ∀ x ∈ (⟨t.msg.kind,t.child,c.exit,c.gasLeft⟩ :: c.observed), x ∈ a.observed :=
        fun _ h => mem _ (List.mem_append_left _ (List.mem_append_right _ h))
      exact ⟨covered _ (sub _ List.mem_cons_self),executed.supported,c,child,
        fun _ h => sub _ (List.mem_cons_of_mem _ h)⟩

end FormalEVM.World.Execution.Coverage
