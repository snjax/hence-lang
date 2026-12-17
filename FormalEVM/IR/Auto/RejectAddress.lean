import FormalEVM.IR.Auto.Stitch

namespace FormalEVM.IR.Auto.Stitch

theorem fitsWidth (x n : Nat) : x >>> n = 0 ↔ x < 2^n := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))]

/-- Replay a checked, exactly priced prefix to its first conditional jump.
    An invalid word must contradict the pass condition, either by itself or
    as part of an OR of guards. The other branch must reach the verified
    rollback sequence with space for its two pushes. -/
macro "reject_width " h:ident " using " "[" mods:ident,* "]"
    " invalid " bad:ident " via " arm:term:max : tactic =>
  `(tactic| (
    stitch_storage $h using [$mods,*] branching
    all_goals
      first
      | exact ⟨_, Region.abort $arm (by simp) $h⟩
      | solve | simp only [Nat.or_eq_zero_iff, fitsWidth, $bad:ident, and_false, false_and] at *))

end FormalEVM.IR.Auto.Stitch
