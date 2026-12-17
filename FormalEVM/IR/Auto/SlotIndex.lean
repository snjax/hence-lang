import Std.Data.HashMap.Lemmas

/-! One reverse index for storage separation in a finite execution.
    The slot can include the contract address. All original rows are
    checked, even if a later insert overwrites an earlier mapping. -/
namespace FormalEVM.IR.Auto.SlotIndex
variable {α β κ : Type} [BEq β] [Hashable β]

def check [DecidableEq κ] (slot : α → β) (key : α → κ) (xs : List α) : Bool :=
  let rows := xs.map fun a => (slot a, key a)
  let inv := rows.foldl (fun (m : Std.HashMap β κ) row => m.insert row.1 row.2) {}
  rows.all fun row => decide (inv[row.1]? = some row.2)

variable {slot : α → β} {key : α → κ} {xs : List α}

theorem sound [DecidableEq κ] (pass : check slot key xs = true)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (eq : slot a = slot b) : key a = key b := by
  unfold check at pass
  dsimp only at pass
  have one := of_decide_eq_true (List.all_eq_true.mp pass _ (List.mem_map_of_mem ha))
  have two := of_decide_eq_true (List.all_eq_true.mp pass _ (List.mem_map_of_mem hb))
  rw [eq] at one
  exact Option.some.inj (one.symm.trans two)

variable [LawfulBEq β]

private theorem lookup (rows : List (β × κ)) (m : Std.HashMap β κ) (slot : β)
    (present : (∃ key, (slot,key) ∈ rows) ∨ (∃ key, m[slot]? = some key)) :
    ∃ key, (rows.foldl (fun (m : Std.HashMap β κ) row => m.insert row.1 row.2) m)[slot]? =
      some key ∧ ((slot,key) ∈ rows ∨ m[slot]? = some key) := by
  induction rows generalizing m with
  | nil =>
    simp at present
    simpa using present
  | cons row rest ih =>
    obtain ⟨i,k⟩ := row
    have step := ih (m.insert i k)
    simp only [List.foldl_cons,List.mem_cons,Prod.mk.injEq,Std.HashMap.getElem?_insert,beq_iff_eq]
      at present step ⊢
    by_cases eq : i = slot
    · subst i
      simp at step ⊢
      obtain ⟨v,hit,h⟩ := step
      exact ⟨v,hit,by grind⟩
    · simp [eq,Ne.symm eq] at present step ⊢
      exact step present

theorem conflict [DecidableEq κ] (bad : check slot key xs = false) :
    ∃ a ∈ xs, ∃ b ∈ xs, slot a = slot b ∧ key a ≠ key b := by
  unfold check at bad
  dsimp only at bad
  obtain ⟨⟨s,x⟩,mem,wrong⟩ := List.all_eq_false.mp bad
  obtain ⟨y,hit,inside⟩ := lookup _ {} s (.inl ⟨x,mem⟩)
  simp only [hit,decide_eq_true_eq,Option.some.injEq] at wrong
  simp at inside mem
  obtain ⟨a,ma,ha,rfl⟩ := mem
  obtain ⟨b,mb,hb,rfl⟩ := inside
  exact ⟨a,ma,b,mb,ha.trans hb.symm,Ne.symm wrong⟩

end FormalEVM.IR.Auto.SlotIndex
