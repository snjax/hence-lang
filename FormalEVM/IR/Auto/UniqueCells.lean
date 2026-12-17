import FormalEVM.IR.Auto.SlotIndex
import FormalEVM.Token.Cells
import Std.Data.HashSet.Lemmas

/-! Remove repeated logical cells before computing storage digests.
    Membership is exact even when the auxiliary hash table has collisions. -/
namespace FormalEVM.IR.Auto.SlotIndex

deriving instance DecidableEq, Hashable for Token.Cell

variable {α β κ : Type}

-- Keep empty domains definitionally empty, including static certificates
-- that only need a table of ABI headers before any request has run.
def unique [BEq α] [Hashable α] (xs : List α) : List α :=
  if xs.isEmpty then [] else (Std.HashSet.ofList xs).toList

theorem mem_unique [BEq α] [Hashable α] [LawfulBEq α] {a : α} {xs : List α} :
    a ∈ unique xs ↔ a ∈ xs := by
  cases xs <;> simp [unique,Std.HashSet.mem_toList,Std.HashSet.mem_ofList]

variable [BEq α] [Hashable α] [LawfulBEq α] [BEq β] [Hashable β] [DecidableEq κ]
    {slot : α → β} {key : α → κ} {xs : List α}

def validate (slot : α → β) (key : α → κ) (xs : List α) (read : β → Nat) (model : α → Nat) : Bool :=
  let rows := (unique xs).map fun a => (a,slot a)
  check Prod.snd (key ∘ Prod.fst) rows &&
    rows.all fun row => decide (read row.2 = model row.1)

theorem validate.sound {read : β → Nat} {model : α → Nat}
    (pass : validate slot key xs read model = true) :
    (∀ a ∈ xs, ∀ b ∈ xs, slot a = slot b → key a = key b) ∧
    (∀ a ∈ xs, read (slot a) = model a) := by
  obtain ⟨ok,bound⟩ := Bool.and_eq_true_iff.mp pass
  have row (a) (h : a ∈ xs) := List.mem_map_of_mem (f := fun a => (a,slot a)) (mem_unique.mpr h)
  exact ⟨fun a ha b hb eq => SlotIndex.sound ok (row a ha) (row b hb) eq,
         fun a ha => of_decide_eq_true (List.all_eq_true.mp bound _ (row a ha))⟩

end FormalEVM.IR.Auto.SlotIndex
