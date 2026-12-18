import FormalEVM.IR.Auto.Batch.PairStorageFrame

/-! These checks consume the same frame predicates exposed by the generator.
Run with lake env lean --trust=0 tests/FixedStorageFrame.lean. -/
namespace FormalEVM.Tests.FixedStorageFrame
open EVM IR.Auto.Batch StorageFrame

variable {σ : Type} {s t : Storage.State} {slots : σ → List Nat} {a b : σ}
  {pairs : σ → Nat → Nat → Nat} {live : LP.Scope}

-- Even a nonzero sentinel beyond both tables is protected.
example (h : Preserved (paired live slots pairs) a b s t)
    (k : Nat) (outside : (slots a).length ≤ k)
    (reserved : ∀ u v, live u v → LP.limit u v ≠ k) : s.current k = t.current k := by
  apply h.read k id
  rintro x y (⟨before,_⟩ | ⟨u,v,active,eq,_⟩)
  · rw [List.getElem?_eq_none outside] at before; contradiction
  · exact (reserved u v active eq).elim

-- A mask can cover just part of a word that changes.
example (h : Preserved (field slots) a b s t) (k mask : Nat)
    (same : (slots a)[k]?.map (· &&& mask) = (slots b)[k]?.map (· &&& mask)) :
    s.current k &&& mask = t.current k &&& mask := by
  apply h.read k (· &&& mask)
  intro x y valid
  simpa only [valid.1,valid.2,Option.map_some,Option.some.injEq] using same

-- Low byte changed as requested. A hidden write in bit 255 is forbidden.
example : ¬ Preserved (field (fun n : Nat => [n])) 5 6
    {current := fun _ => 5} {current := fun _ => 2^255 + 6} := by
  intro h
  have same := h.read 0 (· >>> 8) (by
    intro x y valid
    simp [field] at valid
    rw [← valid.1,← valid.2]
    decide)
  exact (by decide : (5 : Nat) >>> 8 ≠ (2^255 + 6) >>> 8) same

-- A represented allowance cell is not permission to alter it.
example (h : Preserved (paired live slots pairs) a b s t)
    (size : (slots a).length ≤ 2^161) (keep : pairs a = pairs b)
    (x y : Nat) : s.current (LP.limit x y) = t.current (LP.limit x y) := by
  apply h.read (LP.limit x y) id
  rintro m n (⟨before,_⟩ | ⟨u,v,_,_,rfl,rfl⟩)
  · rw [List.getElem?_eq_none (Nat.le_trans size (LP.limit_ge _ _))] at before; contradiction
  · rw [keep]

end FormalEVM.Tests.FixedStorageFrame
