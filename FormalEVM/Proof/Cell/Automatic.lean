import FormalEVM.Proof.Cell.Strict
import FormalEVM.Proof.InlineResult
import FormalEVM.Proof.Guarded

namespace FormalEVM.Proof.Cell
open EVM
variable {c : DSL.Contract} {slot v u : String} {g : Bool}
  {m : DSL.Method} {b : Bytes} {fee peak : Nat} {expr : DSL.Expr}

theorem plainPrecise (shape : DSL.Cell.Shape c slot v u m.result g)
    (inline : InlinePlain m b fee peak) : DSL.Cell.Precise c := by
  refine shape.precise (.inr ?_)
  intro a d n wa wd value
  obtain ⟨r,h,_⟩ := inline.execute a d wa wd [] [] [] (Inline.args a d) [] (by simpa using inline.fits.2)
  have out : m.result.output .uint {args := [a,d]} = some r := h
  obtain ⟨eq,small⟩ := DSL.Cell.output_iff.mp out
  cases value.symm.trans eq
  exact small

theorem bounded (shape : DSL.Cell.Shape c slot v u expr g)
    (safe : ∀ i : Input, ∃ bad a, Guarded (x i) (y i) expr bad a) : DSL.Cell.Precise c := by
  refine shape.precise (.inr ?_)
  intro a d n wa wd value
  obtain ⟨bad,r,h⟩ := safe (Inline.args a d)
  rw [Inline.first wa,Inline.second wd] at h
  rw [h.eval] at value
  split at value <;> cases value
  exact h.word

end FormalEVM.Proof.Cell
