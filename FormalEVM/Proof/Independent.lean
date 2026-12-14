import FormalEVM.Proof.Constant

namespace FormalEVM.EVM
deriving instance DecidableEq for Frame

/-- Validate a fixed number of input-independent instructions between
    two concrete frames, including jumps. The gas count is recomputed. -/
def independentPath (code : Bytes) : Nat → Frame → Option (Nat × Frame)
  | 0, a => some (0,a)
  | n+1, a =>
    if independent code a.pc then
      match step code ⟨[],0⟩ a with
      | .next g b =>
        if g = 0 ∨ b.stack.length > 1024 then none else do
          let (cost,c) ← independentPath code n b
          return (g+cost,c)
      | _ => none
    else none

theorem independent_path {code : Bytes} {n cost : Nat} {a c : Frame}
    (h : independentPath code n a = some (cost,c)) (i : Input) :
    Path code i a cost c := by
  induction n generalizing cost a with
  | zero =>
    rw [independentPath] at h
    cases h
    exact .refl _
  | succ n ih =>
    rw [independentPath] at h
    split at h
    next ok =>
      have e := independent_step code i ⟨[],0⟩ a ok
      cases act : step code ⟨[],0⟩ a <;> rw [act] at h e
      case next g b =>
        dsimp only at h
        split at h
        · contradiction
        cases tail : independentPath code n b with
        | none => rw [tail] at h; contradiction
        | some pair =>
          obtain ⟨r,t⟩ := pair
          rw [tail] at h
          cases h
          exact .cons e (by omega) (ih tail)
      all_goals contradiction
    · contradiction

end FormalEVM.EVM
