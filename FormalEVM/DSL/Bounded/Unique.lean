import FormalEVM.DSL.Bounded

namespace FormalEVM.DSL.Bounded

theorem number_lt (n : Nat) (bs : Bytes) : number n bs < 256^n := by
  induction n generalizing bs with
  | zero => simp [number]
  | succ n ih =>
    have h := Nat.mul_le_mul_right (256^n) (UInt8.toNat_lt (bs.headD 0))
    rw [Nat.succ_mul] at h
    rw [number,Nat.pow_succ']
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ih bs.tail) _) h

theorem number_eq {a b : Bytes} {n : Nat} (len : a.length = b.length)
    (num : number n a = number n b) : a.take n = b.take n := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    cases a <;> cases b <;> simp at len ⊢
    case cons.cons x xs y ys =>
      simp only [number,List.headD_cons,List.tail_cons] at num
      have project (w : UInt8) (tail : Bytes) :
          (w.toNat * 256^n + number n tail) / 256^n = w.toNat := by
        rw [Nat.mul_comm,Nat.mul_add_div (by exact Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt (number_lt n tail),Nat.add_zero]
      have head : x = y := UInt8.toNat_inj.mp (by rw [← project x xs,← project y ys,num])
      subst y
      exact ⟨rfl,ih len (Nat.add_left_cancel num)⟩

theorem Field.holds.unique {s : State} {f : Field} {a b : Bytes}
    (small : f.capacity ≤ 64) (p : f.holds s a) (q : f.holds s b) : a = b := by
  have eq := p.2.symm.trans q.2
  have ha := p.1
  have hb := q.1
  by_cases h : f.capacity ≤ 32
  · simp [words,h] at eq
    simpa [List.take_of_length_le (show a.length ≤ 32 by omega),
      List.take_of_length_le (show b.length ≤ 32 by omega)] using number_eq eq.1 eq.2
  simp [words,h] at eq
  have head := number_eq eq.1 eq.2.1
  have tail := number_eq (by simp [eq.1]) eq.2.2
  rw [List.take_of_length_le (by simp; omega),List.take_of_length_le (by simp; omega)] at tail
  calc
    a = a.take 32 ++ a.drop 32 := (List.take_append_drop ..).symm
    _ = b.take 32 ++ b.drop 32 := by rw [head,tail]
    _ = b := List.take_append_drop ..

end FormalEVM.DSL.Bounded
