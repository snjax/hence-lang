import FormalEVM.World.Surface

namespace FormalEVM.World.Surface

variable {M : Type} {c : DSL.Contract} {sig : M → DSL.Signature} {dec : M → EVM.Input → Prop}

/-- Obligations for the proof of an optimized decoder. Indices and the
    specialized predicates disappear from the final theorem. -/
structure Index (c : DSL.Contract) (M : Type) (sig : M → DSL.Signature)
    (dec : M → EVM.Input → Prop) : Prop where
  exactList : ∀ s, s ∈ c.abi.functions ↔ ∃ m, sig m = s
  accurate : ∀ m i, dec m i ↔ Matches (sig m) i
  unique : ∀ {m n i}, dec m i → dec n i → m = n

theorem listed {xs : List M} (all : ∀ m, m ∈ xs)
    (eq : xs.map sig = c.abi.functions) :
    ∀ s, s ∈ c.abi.functions ↔ ∃ m, sig m = s := by
  intro s
  rw [← eq, List.mem_map]
  exact ⟨fun ⟨m,_,h⟩ => ⟨m,h⟩,fun ⟨m,h⟩ => ⟨m,all m,h⟩⟩

theorem Index.single (index : Index c M sig dec) {m i} (h : dec m i) : Single c i := by
  refine ⟨sig m,⟨(index.exactList _).mpr ⟨m,rfl⟩,(index.accurate m i).mp h⟩,?_⟩
  intro s ok
  obtain ⟨n,rfl⟩ := (index.exactList s).mp ok.1
  exact congrArg sig (index.unique h ((index.accurate n i).mpr ok.2))

theorem Index.iff (index : Index c M sig dec) {i} : Single c i ↔ ∃ m, dec m i := by
  constructor
  · rintro ⟨s,ok,_⟩
    obtain ⟨m,rfl⟩ := (index.exactList s).mp ok.1
    exact ⟨m,(index.accurate _ _).mpr ok.2⟩
  · exact fun ⟨_,h⟩ => index.single h

theorem Index.miss (index : Index c M sig dec) {i} (bad : ¬ Single c i) :
    ∀ m, ¬ dec m i := fun _ h => bad (index.single h)

end FormalEVM.World.Surface
