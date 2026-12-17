import FormalEVM.IR.Auto.Dynamic
import FormalEVM.World.StraightStorage
import FormalEVM.World.ExecutionStorage

/-! Interpret the same certificate in an arbitrary installed world, including
    frames nested inside another contract. The invalid case has no child
    observations and restores the original journal, even at low gas. -/
namespace FormalEVM.IR.Auto.Dynamic
open World World.Execution

def FrameResult (j : State) (f : Frame) (pc cost : Nat) (xs : Option (List Nat)) : Prop :=
  match xs with
  | none => ∃ k, run j f = some (if f.gas < k then ⟨j,.exception,0,[]⟩
      else ⟨j,.reverted [],f.gas-k,[]⟩)
  | some ys => Straight (start j f) cost (next (start j f) cost ⟨pc,ys,[]⟩ j)

def Installed (image : Bytes) (accepts : EVM.Input → Prop) (pc cost : Nat)
    (fs : List Field) : Prop :=
  ∀ (j : State) (f : Frame), World.Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = image →
    accepts (Pure.input f) → FrameResult j f pc cost (stack (f.data.drop 4) fs [])

theorem install {image : Bytes} {accepts : EVM.Input → Prop} {pc cost : Nat} {fs : List Field}
    (proof : ∀ i e s, accepts i → Checked image i e s pc cost fs []) :
    Installed image accepts pc cost fs := by
  intro j f native same ok
  subst image
  have h := proof (Pure.input f) (context j f) (project j f.owner) ok
  change Outcome _ _ _ _ _ _ (stack (f.data.drop 4) fs []) at h
  cases val : stack (f.data.drop 4) fs [] <;> rw [val] at h
  · obtain ⟨k, hk⟩ := h
    exact ⟨k,(of_storage native (hk f.gas)
      (by unfold Region.denied; split <;> simp [observe,Pure.observed,patch_project])).1⟩
  · exact Straight.unchanged (p := start j f) h

end FormalEVM.IR.Auto.Dynamic
