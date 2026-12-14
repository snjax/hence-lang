import FormalEVM.IR.Auto.GroupReady
import FormalEVM.IR.Auto.ProjectionWidths
import FormalEVM.IR.Auto.Remote.Consequences
import FormalEVM.IR.Auto.Remote.Sequence.Consequences
import FormalEVM.DSL.Fixed.Preservation

/-! Extract the common state transition from heterogeneous frame certificates.
A return records the exact overlay, not only the cells in the DSL layout.
A failure restores the entire entry journal. Neither case includes an
unsupported child (run = none). -/
namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 800000

variable {σ : Type} {encode : σ → List Nat} {s t : Storage.State} {a : σ}
    {j : State} {f : World.Frame} {o : Outcome} {d : Endpoint σ}
    {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)}

def Applied (encode : σ → List Nat) (s : Storage.State) (a : σ) (t : Storage.State) :=
  t.current = overlay (encode a) s.current

theorem Applied.fits (h : Applied encode s a t) : Fits encode a t := by
  unfold Applied at h
  unfold Fits
  rw [h]
  funext i
  simp only [overlay]
  cases (encode a)[i]? <;> rfl

theorem Applied.valid (h : Applied encode s a t) (prior : s.Valid)
    (written : Words encode a) : t.Valid := by
  intro i hi
  unfold Applied at h
  rw [h,overlay]
  cases eq : (encode a)[i]? with
  | none => exact prior i hi
  | some v => exact written _ (List.mem_of_getElem? eq)

inductive Effect (encode : σ → List Nat) (j : State) (f : World.Frame)
    (prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)) (o : Outcome) : Prop where
  | abort (failed : o.exit.success = false) (rollback : o.pending = j)
  | commit (tr : Transcript) (r : DSL.Fixed.Result σ)
      (path : prog.replay tr = some (.success r))
      (output : o.exit = .returned (payload r.values))
      (change : Applied encode (project j f.owner) r.state (project o.pending f.owner))
      (release : o.pending.ledger.state.transient f.owner 0 = 0)

namespace Effect

theorem prepend {req : Request} {k : Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)}
    (answer : Reply) (h : Effect encode j f (k answer) o) :
    Effect encode j f (.call req k) o := by
  cases h with
  | abort h eq => exact .abort h eq
  | commit tr r path output change release =>
    exact .commit ((req,answer)::tr) r (by simp [DSL.Fixed.Flow.replay,path]) output change release

private theorem update {anchor : State}
    (patching : o.pending.ledger = (patch anchor f.owner t).ledger)
    (post : t.current = overlay (encode a) (project j f.owner).current) :
    Applied encode (project j f.owner) a (project o.pending f.owner) := by
  change o.pending.ledger.state.current f.owner = _
  rw [patching]
  simpa only [patch,ite_true] using post

theorem remote {held : Bool} {obs : List World.Execution.Observation}
    (proof : Remote.Handles j f held (Remote.Agrees encode d.header (project j f.owner))
      obs prog (some o)) (free : ¬ Gate.locked j f.owner) : Effect encode j f prog o := by
  generalize eq : some o = out at proof
  induction proof with
  | exhausted | denied => cases eq; exact .abort rfl rfl
  | unsupported => contradiction
  | @returned _ r t k raw gas depth state ok =>
    cases eq
    refine .commit [] r rfl (congrArg World.Exit.returned ok.2.1)
      (update state ok.2.2.2.2) ?_
    change k.ledger.state.transient _ _ = _
    rw [state]
    exact Classical.byContradiction free
  | deep _ _ _ ih => exact prepend .reverted (ih eq)
  | @answered _ _ _ _ _ child _ _ _ _ _ _ ih =>
    exact prepend (Remote.decode child.exit) (ih eq)

private theorem replay {anchor : State} {obs : List Observation} {r : DSL.Fixed.Result σ}
    (completed : Remote.Sequence.Completed f anchor r j obs prog) :
    ∃ tr, prog.replay tr = some (.success r) := by
  induction completed with
  | here => exact ⟨[],rfl⟩
  | @deep _ _ req _ _ _ _ _ _ _ ih =>
    obtain ⟨tr,h⟩ := ih
    exact ⟨(req,.reverted)::tr,by simp [DSL.Fixed.Flow.replay,h]⟩
  | @answered _ _ req _ _ _ kind child _ _ _ _ ih =>
    obtain ⟨tr,h⟩ := ih
    exact ⟨(req,kind.reply child.exit)::tr,by simp [DSL.Fixed.Flow.replay,h]⟩

theorem sequence
    (proof : Remote.Sequence.Handles j f (Remote.Sequence.Agrees encode d.header (project j f.owner))
      j [] prog (some o)) (free : ¬ Gate.locked j f.owner) : Effect encode j f prog o := by
  cases ok : o.exit.success with
  | false => exact .abort ok (proof.rollback ok).1
  | true =>
    obtain ⟨anchor,r,t,path,exit,_,state,release,_,post⟩ :=
      proof.result ok (Classical.byContradiction free)
    obtain ⟨tr,h⟩ := replay path
    exact .commit tr r h (exit.trans (congrArg World.Exit.returned post.2.1))
      (update state post.2.2.2) release

end Effect

end FormalEVM.IR.Auto.Coverage
