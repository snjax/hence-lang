import Hence.IR.Auto.ServiceInteractionProbe
import Hence.Market.FrameGas

/-! A rejected child forces rollback. The executable premise starts at
    byte zero with an ordinary frame and consumes no parent receipt.
    Apply the same inversion rule to every admitted gated entry. -/
namespace Hence.Market.Replay
open World World.Execution IR IR.Auto DSL.Exchange.Full ServiceInteractionProbe
attribute [local irreducible] run project
set_option maxHeartbeats 500000

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : DSL.Service.Program} {live : LP.Scope} {j : State} {f : Frame}
  {s t : DSL.State} {o : Outcome}

abbrev readSignatures := ServiceReadResult.signatures imports

def rejectedCall := probe readSignatures

private theorem SwapResult.clear (h : SwapResult actions p j f s o) :
    Clear readSignatures f.owner o.observed := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,reads,ack,paid,_⟩ := h
  exact receipts reads ack paid

private theorem LPReceipt.clear {pool req n model words name args shares}
    (h : LPReceipt actions pool o t req n model words name args shares)
    (ack : ServiceReadResult.acknowledged readSignatures (.call req (.abi (.returned n))) = true) :
    Clear readSignatures pool o.observed := by
  obtain ⟨_,_,_,_,_,read,paid,_⟩ := h
  exact receipts read (Bool.and_eq_true_iff.mpr ⟨ack,rfl⟩) paid

private theorem LPAccounting.clear {words kind}
    (h : LPAccounting actions w j f s o t words kind) :
    Clear readSignatures f.owner o.observed := by
  cases kind
  · exact h.2.2.2.clear rfl
  · obtain ⟨_,_,_,_,_,_,_,_,bill⟩ := h
    exact bill.clear rfl
  · obtain ⟨_,_,_,_,_,_,_,_,bill⟩ := h
    exact bill.clear rfl

theorem Applied.interactions (h : Applied actions w p live j f s o t)
    (gated : w.protection f = .gated) : Clear readSignatures f.owner o.observed := by
  rcases h with ⟨_,_,swap⟩ | ⟨r,_,_,mode,post⟩
  · exact swap.2.2.clear
  cases r with
  | getter _ | update _ =>
    first | obtain ⟨_,_,_,_,_,empty⟩ := post.2.1 | obtain ⟨_,_,_,_,_,empty⟩ := post.1
    simp [Clear, empty]
  | quote _ => rw [mode,Role.protection] at gated; contradiction
  | direct _ | routed _ => exact post.2.2.clear
  | liquidity _ =>
    obtain ⟨_,_,_,lp⟩ := post
    exact lp.accounting.clear

/-- The full journal is restored even if the remaining gas cannot pay for
    the rejection. With a sufficient frame budget and a writable frame,
    the only possibility is the exact source-level empty revert. -/
def Witness.interactionFailures (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (p : DSL.Service.Program) : Prop :=
  ∀ {live j f s v}, LP.Separate live → ServiceReplay.Installed body j f →
    Inputs live j f → StateAt p live (project j f.owner) s → ¬ Gate.locked j f.owner →
    ¬ ServiceReplay.denied p (Pure.input f) → w.protection f = .gated →
    Rejected readSignatures j f v →
    ∃ o, run j f = some o ∧ v ∈ o.observed ∧ failed readSignatures f.owner v = true ∧
      Rollback.Restored j f.gas o ∧
      ((o.exit = .reverted [] ∧ ServiceReplay.SourceRevert p j f s o [] .gated) ∨
       (o.exit = .exception ∧ o.gasLeft = 0 ∧
         (f.readOnly = true ∨ f.gas < w.callBudget actions body f)))

theorem Checked.interactionFailures (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) : w.interactionFailures actions body p := by
  intro live j f s v sep img fit st free allowed gated found
  obtain ⟨o,ran,seen,bad⟩ := found.sound h.opcodes img.image img.native
  have failedExit : o.exit.success = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨_,app,_⟩ := h.stateStep src sep img fit st ran ok free allowed
    rw [app.interactions gated v seen] at bad
    contradiction
  have restored := (h.safety.rollback img.image ran).1 failedExit
  refine ⟨o,ran,seen,bad,restored,?_⟩
  rcases restored.reason with rev | ⟨exc,spent,_⟩
  · left
    have rejection := h.classifiedRule src sep img fit st ran rev
    rw [gated] at rejection
    rcases rejection with ⟨busy,_⟩ | ⟨_,source⟩
    · exact (free busy).elim
    exact ⟨rev.trans (congrArg Exit.reverted source.1), source.1 ▸ source⟩
  · refine .inr ⟨exc,spent,?_⟩
    by_cases static : f.readOnly = true
    · exact .inl static
    right
    apply Nat.lt_of_not_le
    intro enough
    have funded := h.callFunded src img fit sep st free allowed
      (.inl (Bool.eq_false_iff.mpr static)) enough ran
    rw [exc] at funded
    simp at funded

end Hence.Market.Replay
