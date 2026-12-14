import FormalEVM.Proof.Library
import FormalEVM.Proof.Range

namespace FormalEVM.Proof
open EVM

/-- A fragment with a proved total result leaves no failure flag on the
    stack. Its caller can store the value directly, with no jump to revert. -/
structure InlinePlain (m : DSL.Method) (fragment : Bytes) (gas peak : Nat) : Prop where
  fits : 2 ≤ peak ∧ peak ≤ 1024
  execute : ∀ (a b : Nat), a < modulus → b < modulus →
    ∀ (prefixCode suffix mem : Bytes) (i : Input) (stack : List Nat), stack.length + peak ≤ 1024 →
      ∃ result, Correct m.result a b 0 result ∧
        Path (prefixCode ++ (fragment ++ suffix)) i
          ⟨prefixCode.length,a::b::stack,mem⟩ gas
          ⟨prefixCode.length + fragment.length,result::stack,mem⟩

def InlineResult (plain : Bool) (m : DSL.Method) (fragment : Bytes) (gas peak : Nat) : Prop :=
  if plain then InlinePlain m fragment gas peak else Inline m fragment gas peak

/-- DUP2 ADD SWAP1 DUP2 LT compares the sum against the second operand.
    This removes a SWAP from a checked add on two resident stack words. -/
theorem InRange.checkedAddRight {x y a b l h r s : Nat} {e f : DSL.Expr}
    (u : InRange x y e l h a) (v : InRange x y f r s b) :
    Correct (.add e f) x y (flag ((b+a)%modulus < b)) ((b+a)%modulus) := by
  simpa [Correct, DSL.Expr.output, DSL.Expr.eval, u.meaning, v.meaning, Nat.add_comm a b]
    using addition v.word u.word

end FormalEVM.Proof
