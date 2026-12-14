import FormalEVM.World.ExecutionCall

namespace FormalEVM.World.Execution
open Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {p q : Process} {f : Frame} {j : State} {a : Outcome}

private theorem refused_meter (h : beginCall p = .refused q) :
    q.env.gas ≤ p.env.gas := by
  unfold beginCall at h
  dsimp only at h
  split at h <;> try contradiction
  next msg _ =>
    unfold invoke at h
    dsimp only at h
    split at h
    · contradiction
    next funded =>
      split at h <;> try contradiction
      next child _ =>
        split at h <;> try contradiction
        cases h
        let budget := p.env.gas - overhead p msg
        let reserve := forwarded budget msg.requested
        change budget - reserve + (reserve + stipend msg) ≤ p.env.gas
        have charge : stipend msg < overhead p msg := by
          unfold stipend overhead
          dsimp only
          split <;> split <;> omega
        unfold reserve forwarded budget
        omega

private def Safe (p : Process) : Action → Prop
  | .next q => q.env.gas ≤ p.env.gas
  | .enter t => beginCall p = .entered t
  | .halt _ left => left ≤ p.env.gas
  | .unsupported => True

private theorem advance_safe (p : Process) (cost guard : Nat) (cpu : EVM.Frame) (j : State) :
    Safe p (advance p cost guard cpu j) := by
  unfold advance
  split <;> simp [Safe]

private theorem copy_safe (p : Process) (data : Bytes) (to offset size : Nat) (stack : List Nat) :
    Safe p (copy p data to offset size stack) := by
  unfold copy
  dsimp only
  split
  · exact Nat.zero_le _
  exact advance_safe ..

private theorem extra_safe (p : Process) : Safe p (extra p) := by
  unfold extra
  dsimp only
  split <;> first | exact advance_safe .. | exact copy_safe .. | exact Nat.zero_le _ | skip
  all_goals split <;> first | exact advance_safe .. | exact copy_safe .. | exact Nat.zero_le _ | exact True.intro | exact (by assumption : beginCall p = .entered _) | apply refused_meter; assumption

private theorem safe (p : Process) : Safe p (step p) := by
  unfold step
  split
  · exact advance_safe ..
  · split
    · exact Nat.zero_le _
    · exact Nat.sub_le ..
  · exact Nat.zero_le _
  · exact extra_safe _

theorem drive_metered {fuel : Nat} (h : drive j fuel p = some a) :
    a.gasLeft ≤ p.env.gas := by
  induction fuel generalizing j p a with
  | zero => contradiction
  | succ fuel ih =>
    have bounds := safe p
    rw [drive] at h
    cases act : step p with
    | unsupported => rw [act] at h; contradiction
    | halt exit left =>
      rw [act] at bounds h
      cases h
      exact bounds
    | next q =>
      rw [act] at bounds h
      exact Nat.le_trans (ih h) bounds
    | enter t =>
      rw [act] at bounds h
      dsimp only at h
      split at h
      · contradiction
      cases child : drive t.entry fuel (start t.entry t.child) with
      | none => rw [child] at h; contradiction
      | some r =>
        rw [child] at h
        have meter : r.gasLeft ≤ t.child.gas := ih child
        have less : (resume t r).env.gas < p.env.gas := decrease bounds (a := r) meter
        exact Nat.le_trans (ih (p := resume t r) h) (Nat.le_of_lt less)

theorem metered (h : run j f = some a) : a.gasLeft ≤ f.gas := by
  unfold run at h
  split at h
  · contradiction
  exact drive_metered h

end FormalEVM.World.Execution
