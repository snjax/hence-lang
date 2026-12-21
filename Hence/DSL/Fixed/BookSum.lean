import Hence.DSL.Conservation

/-! Shared account arithmetic without syntax or storage assumptions. -/
namespace Hence.DSL.Fixed.BalanceRules

def indexed (funds : Nat → Nat) : DSL.State
  | .field _ owner => funds owner
  | _ => 0

def Sum (supply : Nat) (funds : Nat → Nat) :=
  DSL.FieldTotal (indexed funds) "units" supply ∧ ∀ k, 2^160 ≤ k → funds k = 0

theorem Sum.zero : Sum 0 (fun _ => 0) :=
  ⟨DSL.FieldTotal.zero "units", fun _ _ => rfl⟩

theorem Sum.resize {funds : Nat → Nat} {supply owner amount total : Nat}
    (prev : Sum supply funds) (width : owner < 2^160)
    (equal : total + funds owner = supply + amount) :
    Sum total (fun k => if k = owner then amount else funds k) := by
  obtain ⟨m,h,eq⟩ := DSL.FieldTotal.update (owner := owner)
    (b := indexed fun k => if k = owner then amount else funds k) prev.1
    (fun k ne => by simp [indexed, Ne.symm ne])
  simp only [indexed, ite_true] at eq
  have e : m = total := by omega
  refine ⟨e ▸ h,?_⟩
  intro k hk
  simp only [ite_eq_right (show k ≠ owner by omega)]
  exact prev.2 k hk

end Hence.DSL.Fixed.BalanceRules
