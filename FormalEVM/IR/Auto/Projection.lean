import FormalEVM.IR.Auto.Reads
import FormalEVM.IR.Auto.FrameLink

/-! Check a family of public projections against the same consecutive record
    used for writes. ABI ranges concern values and remain a separate invariant. -/
namespace FormalEVM.IR.Auto.Surface
open EVM FrameProof

variable {σ : Type} {layout : List (FieldRead σ)} {encode : σ → List Nat}
  {a : σ} {s : Storage.State}

def Projection (layout : List (FieldRead σ)) (encode : σ → List Nat) :=
  ∀ a, ∀ r ∈ layout, ((encode a).drop r.slot).take (r.count.getD 1) =
    (List.range (r.count.getD 1)).map (r.get a)

def Representable (layout : List (FieldRead σ)) (a : σ) :=
  ∀ r ∈ layout, ∀ k, k < r.count.getD 1 → r.kind.accepts (r.get a k) = true

theorem Projection.represents (binding : Projection layout encode)
    (fits : Fits encode a s) (limits : Representable layout a) :
    Represents layout a s := by
  intro r mem k lt
  refine ⟨?_,limits r mem k lt⟩
  have same := congrArg (fun xs : List Nat => xs[k]?) (binding a r mem)
  simp only [List.getElem?_take, lt, ↓reduceIte, List.getElem?_drop, List.getElem?_map,
    List.getElem?_eq_getElem (show k < (List.range (r.count.getD 1)).length from by simpa using lt),
    List.getElem_range, Option.map_some] at same
  rw [show s.current = _ from fits,overlay,same]
  rfl

end FormalEVM.IR.Auto.Surface

/-- Compute slot ranges and compare the projections on a symbolic record. -/
macro "verify_projection " rows:ident : tactic =>
  `(tactic| (
    intro state
    simp only [$rows:ident, List.forall_mem_cons, List.not_mem_nil, false_implies]
    repeat' first | constructor | rfl | intro))
