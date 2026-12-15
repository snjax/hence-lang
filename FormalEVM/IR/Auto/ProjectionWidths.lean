import FormalEVM.IR.Auto.Projection

/-! Reuse the full record representation at public getters. A valid EVM
word establishes the width of a uint256. Address, bool and signed outputs
also need their canonical ABI bounds. -/
namespace FormalEVM.IR.Auto
open EVM DSL.Fixed

variable {σ : Type} {encode : σ → List Nat} {a : σ} {s : Storage.State}

namespace FrameProof

def Words (encode : σ → List Nat) (a : σ) := ∀ x ∈ encode a, x < modulus

/-- Fits alone equates mathematical naturals. The word bound comes from
the actual storage and applies only within the addressable slot range. -/
theorem Fits.words (fits : Fits encode a s) (valid : s.Valid)
    (size : (encode a).length ≤ modulus) : Words encode a := by
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hx
  have word := valid k (Nat.lt_of_lt_of_le hk size)
  rw [show s.current = _ from fits,overlay,List.getElem?_eq_getElem hk] at word
  exact word

end FrameProof

namespace Surface
open FrameProof
variable {layout : List (FieldRead σ)}

/-- Residual conditions after deriving all unsigned widths. Array indices
are enumerated from the declaration, including empty arrays. -/
def Narrow (layout : List (FieldRead σ)) (a : σ) :=
  ∀ r ∈ layout, r.kind ≠ .uint → ∀ k ∈ List.range (r.count.getD 1),
    r.kind.accepts (r.get a k) = true

theorem Projection.representable_iff (binding : Projection layout encode)
    (words : Words encode a) : Representable layout a ↔ Narrow layout a := by
  refine ⟨fun h r mem _ k hk => h r mem k (List.mem_range.mp hk), ?_⟩
  intro narrow r mem k hk
  have index := List.mem_range.mpr hk
  by_cases unsigned : r.kind = .uint
  · have cell := List.mem_map_of_mem (f := r.get a) index
    rw [← binding a r mem] at cell
    rw [unsigned,Atom.accepts,decide_eq_true_eq]
    exact words _ (List.mem_of_mem_drop (List.mem_of_mem_take cell))
  exact narrow r mem unsigned k index

/-- For a verified storage layout these remaining ABI checks are both
necessary and sufficient, regardless of the number of public getters. -/
theorem Projection.represents_iff (binding : Projection layout encode)
    (fits : Fits encode a s) (valid : s.Valid) (size : (encode a).length ≤ modulus) :
    Represents layout a s ↔ Narrow layout a := by
  rw [← binding.representable_iff (fits.words valid size)]
  exact ⟨fun h r hr k hk => (h r hr k hk).2, binding.represents fits⟩

end Surface

/-- Normalize only the non-uint ABI conditions of a concrete scalar/array
layout. Sort conjunctions because source order is independent of the predicate.
The rules unfold the source record's accessors and width predicate. -/
macro "verify_narrow " rows:ident " with " "[" rules:ident,* "]" : tactic =>
  `(tactic| simp [Surface.Narrow, $rows:ident, Surface.scalar, Surface.array,
    Atom.accepts, -List.mem_range, List.range_succ, and_assoc, and_left_comm, and_comm, $[$rules:ident],*])

/-- Solve a conjunction of word and narrower bounds from a verified
encoding and the extra source invariants. No fact about a private field
is available unless the encoding contains its value or the caller proves it. -/
macro "derive_widths " words:term "," extra:term " using " layout:ident
    " [" rules:ident,* "]" : tactic =>
  `(tactic| (
    have cells := $words
    have limits := $extra
    simp only [FrameProof.Words, $layout:ident, List.forall_mem_cons,
      List.not_mem_nil, false_implies, modulus] at cells
    try simp only [modulus, $[$rules:ident],*] at limits ⊢
    solve
    | simp only [cells, limits, and_self, and_true, true_and]
    | repeat' first | apply And.intro | (solve | simp only [cells, limits, modulus])))

end FormalEVM.IR.Auto
