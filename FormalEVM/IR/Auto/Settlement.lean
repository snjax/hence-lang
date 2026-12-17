import FormalEVM.IR.Auto.Adjudication
import FormalEVM.DSL.Fixed.Trace

/-! Rejection of a dispatched, unlocked call must have a source-level
derivation. Exception does not entail low gas on a path with external calls.
The full Handles derivation remains available via Checked. -/
namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 800000

variable {σ : Type} {a : σ} {j : State} {f : World.Frame} {o : Outcome}
    {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)}
    {obs : List Observation} {Q : Remote.Postcondition σ}
    {mode : Mode σ} {d : Endpoint σ} {encode : σ → List Nat}

def failureBytes : Option Reason → Bytes
  | none => []
  | some message => Remote.Sequence.reasonData message

/-- Reduce custom-error width without evaluating the selector hash or the
    argument words. This works for symbolic error arguments in proxy proofs. -/
theorem failureBytes_custom_size (decl : ErrorDecl) (values : List Nat)
    (checked : decl.accepts values = true) :
    (failureBytes (some (.custom decl values checked))).length = 4 + 32 * values.length := by
  change (EVM.write 4 decl.selector ++ payload values).length = _
  rw [List.length_append, EVM.write_length, payload_size]

inductive Settlement (prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)) (o : Outcome) : Prop where
  | completed (success : o.exit.success = true)
  | rejected (tr : Transcript) (reason : Option Reason)
      (path : prog.replay tr = some (.revert reason))
      (raw : o.exit = .reverted (failureBytes reason))
  | exceptional (exception : o.exit = .exception) (spent : o.gasLeft = 0)

namespace Settlement

theorem prepend {req : Request} {resume : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)}
    (answer : Reply) (h : Settlement (resume answer) o) :
    Settlement (.call req resume) o := by
  cases h with
  | completed ok => exact .completed ok
  | exceptional ex spent => exact .exceptional ex spent
  | rejected tr reason path raw =>
    exact .rejected ((req,answer)::tr) reason (by simp [DSL.Fixed.Flow.replay,path]) raw

theorem revertPath {raw : Bytes} (h : Settlement prog o) (rejected : o.exit = .reverted raw) :
    ∃ tr reason, prog.replay tr = some (.revert reason) ∧ raw = failureBytes reason := by
  cases h with
  | completed ok => rw [rejected] at ok; contradiction
  | exceptional ex _ => rw [rejected] at ex; contradiction
  | rejected tr reason path eq => exact ⟨tr,reason,path,World.Exit.reverted.inj (rejected.symm.trans eq)⟩

theorem metered {acts : Bool} (h : Metered j f acts prog) (actual : run j f = some o) :
    Settlement prog o := by
  cases h with
  | staticViolation _ _ failed => cases Option.some.inj (actual.symm.trans failed); exact .exceptional rfl rfl
  | returned _ _ bill =>
    obtain ⟨_,_,charge⟩ := bill
    rcases charge.current actual with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .exceptional rfl rfl
    · exact .completed rfl
  | rejected bill =>
    obtain ⟨_,_,charge⟩ := bill
    rcases charge.current actual with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .exceptional rfl rfl
    · exact .rejected [] none rfl rfl
  | explained msg bill =>
    obtain ⟨_,_,charge⟩ := bill
    rcases charge.current actual with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .exceptional rfl rfl
    · exact .rejected [] (some msg) rfl rfl

theorem remote {held : Bool} (h : Remote.Handles j f held Q obs prog (some o)) :
    Settlement prog o := by
  generalize eq : some o = out at h
  induction h with
  | exhausted => cases eq; exact .exceptional rfl rfl
  | denied => cases eq; exact .rejected [] none rfl rfl
  | returned => cases eq; exact .completed rfl
  | unsupported => contradiction
  | deep _ _ _ ih => exact prepend .reverted (ih eq)
  | @answered _ _ _ _ _ child _ _ _ _ _ _ ih =>
    exact prepend (Remote.decode child.exit) (ih eq)

theorem sequence {entry : State}
    (h : Remote.Sequence.Handles entry f Q j obs prog (some o)) : Settlement prog o := by
  generalize eq : some o = out at h
  induction h with
  | exhausted => cases eq; exact .exceptional rfl rfl
  | denied => cases eq; exact .rejected [] none rfl rfl
  | @explained _ _ _ message => cases eq; exact .rejected [] (some message) rfl rfl
  | returned => cases eq; exact .completed rfl
  | unsupported => contradiction
  | deep _ _ _ ih => exact prepend .reverted (ih eq)
  | @answered _ _ _ _ _ _ kind child _ _ _ _ _ _ ih =>
    exact prepend (kind.reply child.exit) (ih eq)

end Settlement

theorem Checked.settlement (h : Checked encode d a j f mode) (actual : run j f = some o) :
    Settlement (Remote.program d a j f) o := by
  cases mode with
  | remote _ =>
    have receipt := FrameProof.Remote.PricedReceipt.receipt h f.gas
    simp only [actual] at receipt
    exact Settlement.remote receipt
  | sequence _ =>
    have receipt := FrameProof.Remote.Sequence.PricedReceipt.receipt h f.gas
    simp only [actual] at receipt
    exact Settlement.sequence receipt
  | _ => exact Settlement.metered (h.metered rfl) actual

end FormalEVM.IR.Auto.Coverage
