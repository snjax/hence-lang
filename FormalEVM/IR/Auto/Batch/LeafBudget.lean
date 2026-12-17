import FormalEVM.IR.Auto.Batch.FrameReplay

/-! Certify exhaustion of a leaf's actual budget. Retry only the failing
instruction with more gas. Re-running the entire frame at a different
budget could change its path via GAS. An invalid opcode, an invalid stack
or a static write still fails the retry. Keep the probe finite to bound
additional allocation on hostile memory arguments. Failure to certify
(for example on a more expensive expansion) is inconclusive. -/
namespace FormalEVM.IR.Auto.Batch.LeafBudget
open World World.Execution

def progress : Action → Bool
  | .next _ | .enter _ | .halt (.returned _) _ | .halt (.reverted _) _ => true
  | _ => false

def topUp (p : Process) (extraGas : Nat) : Process :=
  {p with env := {p.env with gas := p.env.gas + extraGas}}

/-- The exact prefix of local EVM steps, without child calls. -/
inductive Prefix : Process → Process → Prop
  | stop (p) : Prefix p p
  | more {p q last} : step p = .next q → Prefix q last → Prefix p last

def Exhausted (p : Process) : Prop :=
  ∃ last, Prefix p last ∧ step last = .halt .exception 0 ∧
    ∃ n : Nat, 0 < n ∧ progress (step (topUp last n)) = true

private def scan (target : FrameReplay.Writes) : Nat → Process → FrameReplay.Writes → Bool
  | 0, _, _ => false
  | fuel+1, p, w =>
    let act := FrameReplay.advanceFrame p w
    match act.1 with
    | .next q => scan target fuel q act.2
    | .halt .exception 0 =>
      p.observations.isEmpty && w.persistent == target.persistent &&
        w.transient == target.transient && progress (step (topUp p 65536))
    | _ => false

def check (j : State) (f : Frame) (writes : FrameReplay.Writes) : Bool :=
  !Calls.precompile f.codeAt && scan writes (f.gas+1) (start j f) {}

private theorem scan_sound (j : State) (target : FrameReplay.Writes) (n : Nat)
    (p : Process) (w : FrameReplay.Writes) (h : scan target n p w = true) :
    FrameReplay.drive j n p [] w = some ⟨⟨j,.exception,0,[]⟩,[],target⟩ ∧ Exhausted p := by
  induction n generalizing p w with
  | zero => contradiction
  | succ fuel ih =>
    rw [scan] at h
    rw [FrameReplay.drive]
    simp only [FrameReplay.advanceFrame_eq] at h ⊢
    cases act : step p <;> rw [act] at h <;> try contradiction
    case next q =>
      obtain ⟨evm,last,path,why⟩ := ih q _ h
      exact ⟨evm,last,.more act path,why⟩
    case halt e left =>
      cases e <;> cases left <;> try contradiction
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      obtain ⟨⟨⟨silent,hp⟩,ht⟩,more⟩ := h
      have same : w = target := by cases w; cases target; simp_all
      exact ⟨by simp [close,silent,same,Exit.success],p,.stop _,act,65536,by decide,more⟩

/-- Checking the cause also pins the executed writes, rollback of the
whole journal, empty call tree and zero remaining gas. -/
theorem check_sound {j : State} {f : Frame} {w : FrameReplay.Writes} (h : check j f w = true) :
    World.Execution.run j f = some ⟨j,.exception,0,[]⟩ ∧
    FrameReplay.run j f = some ⟨⟨j,.exception,0,[]⟩,[],w⟩ ∧ Exhausted (start j f) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨run,why⟩ := scan_sound j w _ _ _ h.2
  rw [← FrameReplay.run_result, FrameReplay.run, h.1]
  exact ⟨by simp [run],run,why⟩

end FormalEVM.IR.Auto.Batch.LeafBudget
