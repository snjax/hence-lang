import FormalEVM.World.GateFrame

/-! All frames of one read-only subtree see the same ledger. A quote made
    against a committed snapshot needs no extra TSTORE. The caller has to
    establish that the snapshot is committed before starting the subtree. -/
namespace FormalEVM.World.Execution.Gate
open Calls

def Snapshot (base : Ledger Accounts) : Inspection := fun j f a =>
  f.readOnly = true ∧ j.ledger = base ∧ a.pending.ledger = base

variable {base : Ledger Accounts} {j : State} {p : Process} {f : Frame}
  {a : Outcome} {check : Inspection}

theorem staticTree (tree : Watched check j p a) (ro : p.env.readOnly = true)
    (saved : j.ledger = base) (now : p.journal.ledger = base) :
    Watched (Snapshot base) j p a ∧ a.pending.ledger = base := by
  induction tree with
  | next move _ ih =>
    have safe := localStep move
    obtain ⟨rest,last⟩ := ih (safe.mode.trans ro) saved ((safe.static ro).trans now)
    exact ⟨.next move rest,last⟩
  | halt stop =>
    refine ⟨.halt stop,?_⟩
    simp only [close]
    split <;> assumption
  | @enter j p t a b move ran _ _ _ ih ih' =>
    obtain ⟨call,mode⟩ := localEnter move
    obtain ⟨static,unchanged⟩ := static_entry call ro
    have frozen := unchanged.trans now
    obtain ⟨child,last⟩ := ih static frozen frozen
    have after : (resume t b).journal.ledger = base := by
      change (b.finish t.suspended.journal).ledger = base
      unfold Attempt.finish
      split
      · exact last
      · rw [(entered call).touch]; exact now
    obtain ⟨rest,final⟩ := ih' (mode.trans ro) saved after
    exact ⟨.enter move ran ⟨static,frozen,last⟩ child rest,final⟩

theorem staticRun (ran : run j f = some a) (ro : f.readOnly = true) :
    Snapshot j.ledger j f a ∧ Watched (Snapshot j.ledger) j (start j f) a := by
  have tree := (watchRun (protect := fun _ _ _ => True) (fun _ _ => True.intro) rfl ran).2.1
  obtain ⟨all,last⟩ := staticTree tree ro (base := j.ledger) rfl rfl
  exact ⟨⟨ro,rfl,last⟩,all⟩

end FormalEVM.World.Execution.Gate
