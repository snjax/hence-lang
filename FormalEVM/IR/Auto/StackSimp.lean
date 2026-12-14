import FormalEVM.IR.Auto.Emit

/-! Simplify common stack manipulations before unfolding indexed lookup.
This bounds the work the kernel has to do when comparing expressions
that duplicate a symbolic word containing large modular arithmetic. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM

variable {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env} {time x y z : Nat}
    {tail : List Nat → Storage.State → List Nat → Prop}
    {t : Storage.State} {ws xs : List Nat}

theorem dupTop :
    EmitOp.eval data i e time tail (.dup 1) (x::xs) t ws =
    (if (x::xs).length < 1024 then tail (x::x::xs) t ws else False) := by
  simp [EmitOp.eval]

theorem swapNext :
    EmitOp.eval data i e time tail (.swap 1) (x::y::xs) t ws =
    (if (x::y::xs).length ≤ 1024 then tail (y::x::xs) t ws else False) := by
  simp [EmitOp.eval]

theorem swapThird :
    EmitOp.eval data i e time tail (.swap 2) (x::y::z::xs) t ws =
    (if (x::y::z::xs).length ≤ 1024 then tail (z::y::x::xs) t ws else False) := by
  simp [EmitOp.eval]

end FormalEVM.IR.Auto.FrameProof
