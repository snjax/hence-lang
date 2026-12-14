import FormalEVM.IR.CompactSize
import FormalEVM.Proof.Inventory.Surface

namespace FormalEVM.Proof.Inventory
open EVM IR.Region DSL.Inventory

structure Split where
  moves : List Entry
  reads : List Entry
  last : Entry
  pc : Entry → Nat
  fail : Nat
  readPC : Nat
  lastPC : Nat

namespace Split

def views (r : Split) := r.reads ++ [r.last]

def select (r : Split) (i : Input) : Option Entry :=
  if i.data.length < 36 then lookup selectorOf (sig i) r.views
  else lookup selectorOf (sig i) (r.moves ++ r.views)

def valid (r : Split) (d : Scheme) :=
  r.moves.all (fun m => decide (m ∈ d.methods ∧ lengthOf m = 36)) &&
  r.views.all (fun m => decide (m ∈ d.methods ∧ lengthOf m = 4 ∧ selectorOf m % 256 ≠ 0)) &&
  d.methods.all (fun m => decide (
    lookup selectorOf (selectorOf m) (r.moves ++ r.views) = some m ∧
    (lengthOf m < 36 → lookup selectorOf (selectorOf m) r.views = some m)))

variable {r : Split} {d : Scheme} {i : Input} {m : Entry}

/-- The short path drops transfer comparisons altogether. The long path
    retains all views because ABI readers allow arbitrary trailing bytes. -/
theorem classify (ok : r.valid d = true) (z : i.value = 0) :
    r.select i = some m ↔ Accepts d i m := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨moves,reads⟩,both⟩ := ok
  have view : m ∈ r.views → sig i = selectorOf m → Accepts d i m := by
    intro row eq
    obtain ⟨mem,len,nz⟩ := reads m row
    exact ⟨mem,eq,z,len.symm ▸ Compact.fullSelector (i := i) (eq.symm ▸ nz)⟩
  constructor
  · intro chosen
    unfold select at chosen
    split at chosen
    · have h := List.find?_some chosen
      exact view (List.mem_of_find?_eq_some chosen) (of_decide_eq_true h)
    next big =>
      have h := List.find?_some chosen
      have tag := of_decide_eq_true h
      rcases List.mem_append.mp (List.mem_of_find?_eq_some chosen) with row | row
      · obtain ⟨mem,len⟩ := moves m row
        exact ⟨mem,tag,z,by omega⟩
      · exact view row tag
  · rintro ⟨mem,tag,_,size⟩
    obtain ⟨long,short⟩ := both m mem
    unfold select
    rw [tag]
    split
    · exact short (by omega)
    · exact long

end Split
end FormalEVM.Proof.Inventory
