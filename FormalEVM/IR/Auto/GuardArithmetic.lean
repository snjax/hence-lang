import FormalEVM.IR.Auto.Narrow
import FormalEVM.DSL.Checked

namespace FormalEVM.IR.Auto.FrameProof
open EVM DSL.Fixed

/-- A checked ADD emitted with the left operand duplicated on the stack.
Normalize the carry test into exactly the DSL overflow condition. -/
theorem carry {x y : Nat} (hx : x < 2^256) (hy : y < modulus) :
    (x+y)%modulus < x ↔ ¬ y+x < modulus := by
  change x < modulus at hx
  by_cases h : x+y < modulus
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem unwrapped {x y : Nat} (ok : y+x < modulus) : (x+y)%modulus = y+x := by
  rw [Nat.add_comm,Nat.mod_eq_of_lt ok]

theorem checkedAdd (x y : Nat) :
    (monadLift (DSL.Checked.add x y) : DSL.Fixed.Flow Nat) =
      if x+y < modulus then .done (x+y) else .fail := by
  unfold DSL.Checked.add
  split <;> rfl

theorem guardThenFail {α : Type} {p : Prop} [Decidable p] :
    DSL.Fixed.Flow.bind (if p then .done () else .fail)
      (fun _ => (.fail : DSL.Fixed.Flow α)) = .fail := by
  split <;> rfl

theorem timeBound (time : Fin modulus) : time.val < modulus := time.isLt

/-- The proof depends only on the fixed ABI. Extra calldata is ignored,
and all 256-bit words, including the high bit, are legal for uint256. -/
macro "check_widths" "[" rules:ident,* "]" : tactic => `(tactic|
  (intro i
   apply Bool.eq_iff_iff.mpr
   simp [action,WidthGuard.Test.clean,WidthGuard.accepted,Header.accepts,Header.layout,
     Surface.params,DSL.Fixed.accepts,Atom.accepts,Field.layout,WP.words,
     WidthGuard.uint,-Nat.reducePow,List.range_succ,and_assoc,$[$rules:ident],*]
   all_goals (repeat' first | apply and_congr | apply And.intro | exact WidthGuard.uint _ |
     exact ⟨of_decide_eq_true, fun h => decide_eq_true h⟩)))

end FormalEVM.IR.Auto.FrameProof
