import FormalEVM.IR.Auto.Calculations

/-! Keep branch assumptions out of symbolic execution. In particular, rewriting
    beneath a checked arithmetic instruction need not perform simplification
    under a universally quantified guard for each previous instruction. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM

def verifyGuard (lhs rhs stack : Nat) (ok bad next : Prop) :=
  lhs < modulus ∧ rhs < modulus ∧ stack + 24 ≤ 1024 ∧ (¬ ok → bad) ∧ (ok → next)

theorem verifyAdd (x y : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :
    Arithmetic.eval .add x y xs bad next ↔
    verifyGuard x y xs.length (x+y < modulus) bad (next ((x+y)::xs)) :=
  arithmeticAdd _ _ _ _ _

theorem verifyMul (x y : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :
    Arithmetic.eval .mul x y xs bad next ↔
    verifyGuard x y xs.length (y*x < modulus) bad (next ((y*x)::xs)) :=
  arithmeticMul _ _ _ _ _

theorem verifySub (x y : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :
    Arithmetic.eval .sub x y xs bad next ↔
    verifyGuard x y xs.length (y ≤ x) bad (next ((x-y)::xs)) :=
  arithmeticSub _ _ _ _ _

theorem verifyDiv (x y : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :
    Arithmetic.eval .div x y xs bad next ↔
    verifyGuard x y xs.length (y ≠ 0) bad (next ((x/y)::xs)) := by
  simp only [arithmeticDiv, verifyGuard, ne_eq, Decidable.not_not]

def verifyCall (args : List Nat) (shape accept : Prop) (rest reserve : Nat)
    (res : Option Nat) (bad : Prop) (next : Nat → Prop) :=
  shape ∧ Checked.Words args ∧ accept ∧ rest+reserve ≤ 1024 ∧
    (res = none → bad) ∧ ∀ x, res = some x → x < modulus → next x

theorem verifyKernel (k : Kernel) (ret : Nat) (xs : List Nat) (bad : Prop) (next : List Nat → Prop) :
    Kernel.eval k ret xs bad next ↔
    let args := xs.take k.arity
    let tail := xs.drop (k.arity + 1)
    verifyCall args (xs = args ++ ret::tail ∧ args.length = k.arity) (k.accepts args)
      tail.length k.reserve (k.apply args) bad (fun x => next (x::tail)) := by
  simp only [Kernel.eval, verifyCall, and_assoc]

end FormalEVM.IR.Auto.FrameProof
