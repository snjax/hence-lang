import FormalEVM.Proof.Meter

namespace FormalEVM.EVM.Storage

theorem readBound (warm : Bool) : sloadCost warm ≤ 2100 := by
  unfold sloadCost
  split <;> decide

theorem writeBound (s : State) (e : Env) (key value : Nat) :
    writePrice s e key value ≤ 22100 := by
  unfold writePrice sstoreCost
  repeat' first | split | decide

private theorem warmed (original current value : Nat) :
    sstoreCost true original current value ≤ 20000 := by
  unfold sstoreCost
  repeat' first | split | decide | contradiction

theorem writeTouched (s : State) (e : Env) (key value : Nat) :
    writePrice (s.touch key) e key value ≤ 20000 := by
  rw [writePrice,show (s.touch key).warm key = true by simp [State.touch]]
  exact warmed _ _ _

/-- A debit of a positive amount cannot be a fresh zero-to-nonzero
    allocation. The preceding read also warmed the key. -/
theorem writeDebit (s : State) (e : Env) (key value : Nat) (funds : s.current key ≠ 0) :
    writePrice (s.touch key) e key value ≤ 2900 := by
  rw [writePrice,show (s.touch key).warm key = true by simp [State.touch]]
  change sstoreCost true _ (s.current key) _ ≤ _
  rw [sstoreCost,ite_eq_left (show true = true from rfl)]
  split
  · decide
  next eq =>
    rw [ite_eq_right (show e.original key ≠ 0 by intro zero; exact eq (.inr (by rwa [zero])))]
    decide

namespace Meter

def Within (m : Meter) (n : Nat) : Prop := m.cost ≤ n ∧ m.need ≤ n

theorem Within.seq {a b : Meter} {n k : Nat} (p : a.Within n) (q : b.Within k) :
    (a.seq b).Within (n+k) := by
  unfold Within Meter.seq at *
  dsimp only
  omega

theorem fixedWithin (n : Nat) : (fixed n).Within n := ⟨.refl,.refl⟩

theorem putWithin (s : State) (e : Env) (key value : Nat) : (put s e key value).Within 22100 := by
  have h := writeBound s e key value
  exact ⟨h,Nat.max_le.mpr ⟨by decide,h⟩⟩

end Meter
end FormalEVM.EVM.Storage
