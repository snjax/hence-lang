import FormalEVM.IR.Auto.Batch.Mixed

/-! Assemble the four ordinary Fixed groups with two extra groups whose
properties need additional state. The algorithm checks a permutation of
the original method indices. No equality on endpoint closures is needed. -/
namespace FormalEVM.IR.Auto.Batch.PairGroups
open EVM DSL.Fixed Coverage FrameProof

/-- The ordinary groups have exactly the proof obligations of Mixed.certify. -/
abbrev regular := @Mixed.regular

/-- The permutation guarantees every original index is certified exactly
once. Keep explicit membership in each branch for group-specific invariants. -/
theorem coverage {guarded : Bool} {σ : Type} {rt : Bytes} {router : Bucket.Plan} {encode : σ → List Nat}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (Group σ)}
    {r w : List Nat} {P Q : Endpoint σ → Prop}
    (proofs : Proofs rt router encode events ds gs guarded)
    (readers : ∀ d ∈ pick ds r, P d)
    (writers : ∀ d ∈ pick ds w, Q d)
    (partition : (gs.flatMap Group.indices ++ r ++ w).Perm (List.range ds.length)) :
    ∀ d ∈ ds,
      (d ∈ pick ds (gs.flatMap Group.indices) ∧ Proved rt router encode events ds gs d guarded) ∨
      (d ∈ pick ds r ∧ P d) ∨ (d ∈ pick ds w ∧ Q d) := by
  intro d mem
  obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have selected {ids : List Nat} (h : k ∈ ids) : ds[k] ∈ pick ds ids :=
    List.mem_filterMap.mpr ⟨k,h,List.getElem?_eq_getElem lt⟩
  have hit := partition.mem_iff.mpr (List.mem_range.mpr lt)
  simp only [List.mem_append] at hit
  rcases hit with (ordinary | read) | write
  · obtain ⟨g,present,index⟩ := List.mem_flatMap.mp ordinary
    exact .inl ⟨selected ordinary,g,present,selected index,proofs.member present _ (selected index)⟩
  · exact .inr (.inl ⟨selected read,readers _ (selected read)⟩)
  · exact .inr (.inr ⟨selected write,writers _ (selected write)⟩)

end FormalEVM.IR.Auto.Batch.PairGroups
