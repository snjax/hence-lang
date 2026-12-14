import FormalEVM.IR.Auto.Remote.Replay
import FormalEVM.IR.Auto.Delayed

/-! Do not recurse on the remainder of a trace before the next EVM stack
    is known. Arithmetic branches also remain folded until the stack
    and memory have been computed. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed

def continueStep {σ : Type} (data : Nat → Nat) (i : EVM.Input) (e : Storage.Env)
    (time : Nat) (held : Bool) (Q : Postcondition σ) (tail : Trace)
    (ws : List Nat) (prog : DSL.Fixed.Flow (Result σ)) : Option (List Nat × Storage.State) → Prop
  | some (ys,u) => if ys.length ≤ 1024 then tail.eval data i e time held Q ys u ws prog else False
  | none => False

theorem nextStep {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {time : Nat} {held : Bool} {Q : Postcondition σ} {tail : Trace}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)} {op : WP.Op} :
    Trace.eval data i e time held Q (.op (.next op) tail) xs t ws prog =
      continueStep data i e time held Q tail ws prog (op.exec data i e xs t) := by
  simp only [Trace.eval,safeOp,EmitOp.eval,true_and]
  cases op.exec data i e xs t <;> rfl

end FormalEVM.IR.Auto.FrameProof.Remote
