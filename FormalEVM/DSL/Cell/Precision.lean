import FormalEVM.DSL.Cell.Mean

namespace FormalEVM.DSL.Cell

/-- If an unguarded write and an out-of-range result could fail in the
    same static call, the distinction between REVERT and an exceptional halt
    depends on which check happens first. Either a source guard or a range
    proof is sufficient to rule out that ambiguity. -/
def Precise (c : Contract) : Prop :=
  ∀ slot v u expr guarded, Shape c slot v u expr guarded →
    guarded = true ∨ ∀ x y n, x < 2^256 → y < 2^256 →
      expr.eval {args := [x,y]} = some n → n < 2^256

variable {c : Contract} {slot v u : String} {expr : Expr} {guarded : Bool}

theorem Shape.precise (shape : Shape c slot v u expr guarded)
    (pre : guarded = true ∨ ∀ x y n, x < 2^256 → y < 2^256 →
      expr.eval {args := [x,y]} = some n → n < 2^256) : Precise c := by
  intro t a b f g other
  have eq : [t] = [slot] := (congrArg Contract.scalars other.2.2.2).symm.trans
    (congrArg Contract.scalars shape.2.2.2)
  have same := other.methods.symm.trans shape.methods
  simp only [List.cons.injEq,and_true] at eq same
  subst t
  have result : bind slot f = bind slot expr := congrArg Method.result same.2
  have names := congrArg (unbind slot) result
  rw [unbind_bind _ other.formula,unbind_bind _ shape.formula] at names
  have ef := Option.some.inj names
  have sizes := congrArg (fun m => m.body.length) same.2
  have mode : g = guarded := by
    cases g <;> cases guarded <;> first | rfl | simp [setter] at sizes
  rw [ef,mode]
  exact pre

theorem guardedPrecise (shape : Shape c slot v u expr true) : Precise c :=
  shape.precise (.inl rfl)

theorem meanPrecise {d : Nat} (shape : Shape c slot v u (Mean.formula d) guarded)
    (divisor : 2 ≤ d) : Precise c := by
  refine shape.precise (.inr ?_)
  intro x y n left right value
  obtain ⟨eq,lt⟩ := output_iff.mp (Mean.computes divisor left right)
  rw [eq] at value
  cases value
  exact lt

end FormalEVM.DSL.Cell
