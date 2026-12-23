import Hence.World.ExecutionHistory
import Hence.World.Fuel

/-! The way of a process through its own code. -/
namespace Hence.Core.Sound
open EVM (Hash)
open World World.Calls World.Execution

variable [Hash] {p q r : Process}

/-- Instructions of one frame, one after the other. -/
inductive Steps : Process → Process → Prop
  | refl (p : Process) : Steps p p
  | next {p q r : Process} (act : step p = .next q) (rest : Steps q r) : Steps p r

theorem Steps.trans (a : Steps p q) (b : Steps q r) : Steps p r := by
  induction a with
  | refl => exact b
  | next act _ ih => exact .next act (ih b)

theorem Steps.eval (a : Steps p q) (j : State) : eval j p = eval j q := by
  induction a with
  | refl => rfl
  | next act _ ih => exact (eval_next act j).trans ih

theorem Steps.image (a : Steps p q) : image q = Execution.image p := by
  induction a with
  | refl => rfl
  | next act _ ih => exact ih.trans (next_image act)

/-- A run ends in one place. -/
theorem Steps.ends {e e' : Exit} {n n' : Nat} (a : Steps p q) (b : Steps p r)
    (x : step q = .halt e n) (y : step r = .halt e' n') : q = r := by
  induction a with
  | refl =>
    cases b with
    | refl => rfl
    | next act => rw [x] at act; contradiction
  | next act _ ih =>
    cases b with
    | refl => rw [y] at act; contradiction
    | next act' rest =>
      rw [act] at act'
      cases act'
      exact ih rest x

end Hence.Core.Sound
