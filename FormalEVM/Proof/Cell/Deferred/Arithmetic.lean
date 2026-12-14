import FormalEVM.Proof.Guarded
import FormalEVM.Proof.InlineResult
import FormalEVM.DSL.Cell

namespace FormalEVM.Proof.Cell.Deferred
open EVM

/-- Separate domain failure at the let binding from a later ABI overflow.
    The residue matters even on overflow since SSTORE is priced on that word. -/
structure Residue (x y : Nat) (e : DSL.Expr) (invalid bad n : Nat) : Prop where
  absent : invalid ≠ 0 → e.eval {args := [x,y]} = none
  present : invalid = 0 → ∃ v, e.eval {args := [x,y]} = some v ∧
    n = v % modulus ∧ (bad = 0 ↔ v < modulus)

namespace Residue
variable {x y a b p q l h r t : Nat} {e f : DSL.Expr}

private theorem iff_lt {v bad n : Nat} (value : e.eval {args := [x,y]} = some v)
    (check : Correct e x y bad n) : bad = 0 ↔ v < modulus := by
  unfold Correct at check
  constructor
  · intro ok
    rw [ite_eq_left ok] at check
    obtain ⟨eq,lt⟩ := DSL.Cell.output_iff.mp check
    cases (value.symm.trans eq)
    exact lt
  · intro small
    rw [DSL.Cell.output_iff.mpr ⟨value,small⟩] at check
    split at check <;> first | assumption | contradiction

theorem add (u : Guarded x y e p a) (v : Guarded x y f q b) :
    Residue x y (.add e f) (q ||| p) (flag (a > (a+b)%modulus)) ((a+b)%modulus) := by
  constructor
  · intro no
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
      simp [DSL.Expr.eval,u.eval,v.eval,hp,hq] at no ⊢
  · intro ok
    obtain ⟨hq,hp⟩ := Nat.or_eq_zero_iff.mp ok
    refine ⟨a+b,by simp [DSL.Expr.eval,u.eval,v.eval,hp,hq],rfl,?_⟩
    exact iff_lt (v := a+b) rfl (addition u.word v.word)

theorem mul (u : Guarded x y e p a) (v : Guarded x y f q b) :
    Residue x y (.mul e f) (p ||| q)
      ((flag (flag (a = 0) = 0) * (b ^^^ ((a*b)%modulus / a)))%modulus) ((a*b)%modulus) := by
  constructor
  · intro no
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
      simp [DSL.Expr.eval,u.eval,v.eval,hp,hq] at no ⊢
  · intro ok
    obtain ⟨hp,hq⟩ := Nat.or_eq_zero_iff.mp ok
    refine ⟨a*b,by simp [DSL.Expr.eval,u.eval,v.eval,hp,hq],rfl,?_⟩
    exact iff_lt (v := a*b) rfl (multiplication (x := a) v.word)

theorem checkedAdd (u : InRange x y e l h a) (v : InRange x y f r t b) :
    Residue x y (.add e f) 0 (flag (a > (a+b)%modulus)) ((a+b)%modulus) :=
  add (.plain u) (.plain v)

theorem checkedMul (u : InRange x y e l h a) (v : InRange x y f r t b) :
    Residue x y (.mul e f) 0
      ((flag (flag (a = 0) = 0) * (b ^^^ ((a*b)%modulus / a)))%modulus) ((a*b)%modulus) :=
  mul (.plain u) (.plain v)

theorem checkedAddRight (u : InRange x y e l h a) (v : InRange x y f r t b) :
    Residue x y (.add e f) 0 (flag ((b+a)%modulus < b)) ((b+a)%modulus) := by
  have value : (DSL.Expr.add e f).eval {args := [x,y]} = some (b+a) := by
    simp [DSL.Expr.eval,u.meaning,v.meaning,Nat.add_comm a b]
  exact ⟨fun h => (h rfl).elim,fun _ => ⟨_,value,rfl,iff_lt value (u.checkedAddRight v)⟩⟩

end Residue

def flags (mixed : Bool) (invalid bad n : Nat) (stk : List Nat) :=
  if mixed then invalid::bad::n::stk else bad::n::stk

structure InlineLast (mixed : Bool) (m : DSL.Method) (fragment : Bytes) (gas peak : Nat) : Prop where
  fits : 2 ≤ peak ∧ peak ≤ 1024
  execute : ∀ (a b : Nat), a < modulus → b < modulus →
    ∀ (prefixCode suffix mem : Bytes) (i : Input) (stack : List Nat), stack.length + peak ≤ 1024 →
      ∃ invalid bad n, Residue a b m.result invalid bad n ∧ (mixed = false → invalid = 0) ∧
        Path (prefixCode ++ (fragment ++ suffix)) i
          ⟨prefixCode.length,a::b::stack,mem⟩ gas
          ⟨prefixCode.length + fragment.length,flags mixed invalid bad n stack,mem⟩

end FormalEVM.Proof.Cell.Deferred
