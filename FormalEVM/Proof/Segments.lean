import FormalEVM.EVM.Storage
import FormalEVM.Proof.Constant

namespace FormalEVM.EVM.Storage

/-- A segment with no extra minimum gas beyond the sum of opcode fees. -/
abbrev Plain (code : Bytes) (i : Input) (e : Env) (a : Frame) (s : State)
    (g : Nat) (b : Frame) (t : State) := Path code i e a s g g b t

variable {code : Bytes} {i : Input} {e : Env} {a b c : Frame} {s t u : State}
         {g k cost need : Nat} {r : Bool} {data : Bytes}

theorem first (h : step code i e a s = .next g 0 b t)
    (bounds : 0 < g ∧ g ≤ cost ∧ b.stack.length ≤ 1024)
    (tail : Plain code i e b t (cost-g) c u) :
    Plain code i e a s cost c u := by
  have p := Path.cons h ⟨bounds.1,bounds.2.2⟩ tail
  rw [Nat.zero_max,Nat.add_sub_of_le bounds.2.1] at p
  exact p

theorem join (p : Plain code i e a s g b t) (q : Plain code i e b t k c u) :
    Plain code i e a s (g+k) c u := by
  simpa only [Nat.max_eq_right (Nat.le_add_right g k)] using p.trans q

theorem one (h : step code i e a s = .next g 0 b t)
    (bounds : 0 < g ∧ b.stack.length ≤ 1024) : Plain code i e a s g b t := by
  simpa only [Nat.add_zero,Nat.zero_max] using Path.cons h bounds (.refl b t)

/-- One SSTORE including its stipend guard. -/
theorem guarded (h : step code i e a s = .next g k b t)
    (bounds : 0 < g ∧ b.stack.length ≤ 1024) : Path code i e a s g (max k g) b t := by
  simpa only [Nat.add_zero] using Path.cons h bounds (.refl b t)

theorem finish (p : Path code i e {} s cost need b t)
    (h : step code i e b t = .halt g r data) (gas : Nat) :
    run code i e gas s =
      if gas < max need (cost+g) then (.exception,s)
      else (.done r data (gas-(cost+g)), if r then s else t) :=
  p.terminal h (Nat.lt_succ_self _)

theorem fail (p : Path code i e {} s cost need b t)
    (h : step code i e b t = .exception) (gas : Nat) :
    run code i e gas s = (.exception,s) := by
  have tail : ∀ n x, x < n → drive code i e s n x b t = (.exception,s) := by
    rintro (_|n) x hx
    · omega
    · rw [drive,h]
  unfold run
  rw [p.drive_to (Nat.lt_succ_self _) (fun _ => (.exception,s)) tail, ite_self]

theorem stop (p : Plain code i e {} s cost b t)
    (h : step code i e b t = .halt 0 r data) (gas : Nat) :
    run code i e gas s =
      if gas < cost then (.exception,s)
      else (.done r data (gas-cost), if r then s else t) := by
  rw [finish p h, Nat.add_zero, Nat.max_self]

end FormalEVM.EVM.Storage
