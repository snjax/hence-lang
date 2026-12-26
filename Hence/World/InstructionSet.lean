import Hence.World.Fuel

/-! Opcode coverage and fallthrough for journal-aware instructions. The
    checker applies to any stack size and gas budget. Exceptions terminate the
    frame, and a refused call advances just like a resumed one. -/
namespace Hence.World.Execution
open Calls

/-- Additional runtime instructions, including all call kinds handled by
    `beginCall`. The callee's code requires a separate check. -/
def supportedExtra (op : Nat) : Bool :=
  [0x30, 0x31, 0x37, 0x3b, 0x3d, 0x3e, 0x42, 0x47, 0x5a, 0x5c, 0x5d, 0x5e,
   0xf1, 0xf4, 0xfa].contains op

private def Fallthrough (p : Process) (op : Nat) : Action → Prop
  | .next q => q.cpu.pc = p.cpu.pc + 1 ∧ EVM.width op = 0
  | .enter t => t.suspended.cpu.pc = p.cpu.pc + 1 ∧ EVM.width op = 0
  | .halt .. => True
  | .unsupported => supportedExtra op = false

private theorem advance_ok (p : Process) (op fee stack memory j)
    (w : EVM.width op = 0) :
    Fallthrough p op (advance p fee 0 ⟨p.cpu.pc + 1, stack, memory⟩ j) := by
  unfold advance
  split
  · trivial
  · exact ⟨rfl, w⟩

private theorem copy_ok (p : Process) (op bs dst off size rest) {mem : Bool} (w : EVM.width op = 0) :
    Fallthrough p op (copy p bs dst off size rest mem) := by
  unfold copy
  dsimp only
  split
  · trivial
  · exact advance_ok _ _ _ _ _ _ w

private def callAction : Begin Accounts Observation → Action
  | .exception => .halt .exception 0
  | .refused q => .next q
  | .answered t a => .next (finishCall t a)
  | .entered t => .enter t
  | .unsupported => .unsupported

private theorem dial_ok (p : Process)
    (other : parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .unsupported →
      supportedExtra ((image p)[p.cpu.pc]?.getD 0).toNat = false) :
    Fallthrough p ((image p)[p.cpu.pc]?.getD 0).toNat
      (callAction (dial p)) := by
  unfold dial
  dsimp only
  split
  · exact other (by assumption)
  · trivial
  next msg parsed =>
    have w : EVM.width ((image p)[p.cpu.pc]?.getD 0).toNat = 0 := by
      unfold parse at parsed
      unfold EVM.width image
      split at parsed <;> first | contradiction | (split <;> omega)
    simp only [invoke]
    split
    · trivial
    split
    · trivial
    split <;> exact ⟨rfl, w⟩

private theorem call_ok (p : Process)
    (other : parse ((image p)[p.cpu.pc]?.getD 0) p.cpu.stack = .unsupported →
      supportedExtra ((image p)[p.cpu.pc]?.getD 0).toNat = false) :
    Fallthrough p ((image p)[p.cpu.pc]?.getD 0).toNat
      (callAction (beginCall p)) := by
  have dials : Fallthrough p ((image p)[p.cpu.pc]?.getD 0).toNat (callAction (dial p)) := dial_ok p other
  cases h : beginCall p with
  | exception => trivial
  | unsupported => rw [begin_unsupported h] at dials; exact dials
  | refused q => rw [begin_refused h] at dials; exact dials
  | entered t => rw [(begin_entered h).1] at dials; exact dials
  | answered t a => rw [(answered h).dials] at dials; exact dials

private theorem extra_ok (p : Process) :
    Fallthrough p ((image p)[p.cpu.pc]?.getD 0).toNat (extra p) := by
  unfold extra
  dsimp only
  split
  all_goals repeat' first
    | exact advance_ok _ _ _ _ _ _ (by unfold EVM.width; split <;> omega)
    | exact copy_ok _ _ _ _ _ _ _ (by unfold EVM.width; split <;> omega)
    | exact True.intro
    | apply call_ok
    | split
  intro un
  unfold parse at un
  split at un <;> try contradiction
  simp [supportedExtra]
  grind

theorem supported_extra {p : Process}
    (h : supportedExtra ((image p)[p.cpu.pc]?.getD 0).toNat = true) :
    extra p ≠ .unsupported := by
  intro fail
  have ok := extra_ok p
  rw [fail] at ok
  exact Bool.noConfusion (h.symm.trans ok)

theorem extra_destination {p q : Process} (h : extra p = .next q) :
    q.cpu.pc = p.cpu.pc + 1 + EVM.width ((image p)[p.cpu.pc]?.getD 0).toNat := by
  have ok := extra_ok p
  rw [h] at ok
  obtain ⟨dest, width⟩ := ok
  rw [width]
  exact dest

theorem call_destination [H : EVM.Hash] {p : Process} {t : Call} (h : step p = .enter t) (a : Outcome) :
    (resume t a).cpu.pc = p.cpu.pc + 1 + EVM.width ((image p)[p.cpu.pc]?.getD 0).toNat := by
  have enter : extra p = .enter t := by
    unfold step at h
    split at h <;> first
      | exact h
      | contradiction
      | (unfold advance at h; split at h <;> contradiction)
      | (split at h <;> contradiction)
  have ok := extra_ok p
  rw [enter] at ok
  obtain ⟨dest, width⟩ := ok
  rw [width]
  exact dest

end Hence.World.Execution
