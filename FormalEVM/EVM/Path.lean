import FormalEVM.EVM.Replay

namespace FormalEVM.EVM

/-- A finite chain of verified nonterminal instructions ending at a cut point.
    It cannot be established by equating two failed executions. -/
inductive Path (code : Bytes) (i : Input) : Frame → Nat → Frame → Prop
  | refl (a) : Path code i a 0 a
  | cons {a b c g paid}
      (h : step code i a = .next g b)
      (limit : 0 < g ∧ b.stack.length ≤ 1024)
      (tail : Path code i b paid c) : Path code i a (g+paid) c

namespace Path
variable {code : Bytes} {i : Input} {a b c : Frame} {g cost extra : Nat}

theorem first (h : step code i a = .next g b)
    (bounds : 0 < g ∧ g ≤ cost ∧ b.stack.length ≤ 1024)
    (tail : Path code i b (cost-g) c) : Path code i a cost c := by
  have p := Path.cons h ⟨bounds.1,bounds.2.2⟩ tail
  rwa [Nat.add_sub_of_le bounds.2.1] at p

theorem trans (p : Path code i a cost b) (q : Path code i b extra c) :
    Path code i a (cost+extra) c := by
  induction p with
  | refl => simpa using q
  | cons h l _ ih => rw [Nat.add_assoc]; exact .cons h l (ih q)

/-- Use a segment in a proof of a complete run. The continuation receives
    exactly the remaining gas. Exhaustion in the segment cannot reach it. -/
theorem drive_to (p : Path code i a cost b) {gas fuel : Nat} (hf : gas < fuel)
    (k : Nat → Result)
    (tail : ∀ n g, g < n → drive code i n g b = k g) :
    drive code i fuel gas a = if gas < cost then .exception else k (gas-cost) := by
  induction p generalizing gas fuel with
  | refl => simpa using tail fuel gas hf
  | @cons a b c g paid h bounds _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [drive,h]
      split
      · rw [ite_eq_left (by omega)]
      · rw [ih (by omega) tail, Nat.sub_sub]
        split <;> split <;> first | rfl | omega

theorem underfunded (p : Path code i a cost b) {gas fuel : Nat}
    (hf : gas < fuel) (low : gas < cost) : drive code i fuel gas a = .exception := by
  induction p generalizing gas fuel with
  | refl => omega
  | cons h bounds _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [drive,h]
      split
      · rfl
      · apply ih <;> omega

end Path
end FormalEVM.EVM
