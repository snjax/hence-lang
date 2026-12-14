import FormalEVM.IR.Checked.Program

/-! For large images the original region checker traverses the entire
    prefix for each opcode. The cursor consumes the prefix once. Offsets
    beyond the image still use the machine's zero padding semantics. -/
namespace FormalEVM.IR.Checked.Cursor
open EVM

theorem sees_add (c : Bytes) (base pc : Nat) (ops : List Region.Insn) :
    Region.sees c (base + pc) ops = Region.sees (c.drop base) pc ops := by
  induction ops generalizing pc with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp only [Region.sees, List.getElem?_drop, List.drop_drop, Nat.add_assoc, ih]

/-- Advance by the full PUSH width, including any virtual zero bytes. -/
def sees (c : Bytes) : List Region.Insn → Bool
  | [] => true
  | .op b :: tail =>
    decide ((c[0]?.getD 0).toNat = b) && sees (c.drop 1) tail
  | .lit w v :: tail =>
    decide ((c[0]?.getD 0).toNat = 95+w) &&
    decide (read w (c.drop 1) = v) && sees (c.drop (1+w)) tail

theorem sees_eq (c : Bytes) (pc : Nat) (ops : List Region.Insn) :
    Region.sees c pc ops = sees (c.drop pc) ops := by
  induction ops generalizing pc with
  | nil => rfl
  | cons op ops ih =>
    cases op <;>
      simp only [Region.sees, sees, List.getElem?_drop, List.drop_drop, Nat.add_zero,
        Nat.add_assoc, ih]

theorem check_add (c : Bytes) (reject base depth : Nat) (op : Op) :
    op.check c reject base depth = op.check (c.drop base) reject 0 depth := by
  cases op <;> simp only [Op.check, Nat.zero_add, ← sees_add, Nat.add_zero]

theorem next_add (reject base : Nat) (op : Op) :
    op.next reject base = base + op.next reject 0 := by
  cases op <;> simp [Op.next,Nat.add_assoc]

def scan (reject depth : Nat) (c : Bytes) : List Op → Bool
  | [] => true
  | op::ops => decide (depth ≤ 21) && op.check c reject 0 depth &&
      scan reject (op.depth depth) (c.drop (op.next reject 0)) ops

def check (c : Bytes) (reject pc depth : Nat) (ops : List Op) :=
  scan reject depth (c.drop pc) ops

theorem check_eq (c : Bytes) (reject pc depth : Nat) (ops : List Op) :
    Ops.check c reject pc depth ops = check c reject pc depth ops := by
  unfold check
  induction ops generalizing pc depth with
  | nil => rfl
  | cons op ops ih =>
    rw [Ops.check,scan,ih,check_add,next_add,List.drop_drop]

/-- Anchor any check at or beyond a shared verified image suffix. -/
theorem window_eq {c suffix : Bytes} {start : Nat}
    (eq : c.drop start = suffix) (pc : Nat) (ok : start ≤ pc) :
    c.drop pc = suffix.drop (pc - start) := by
  rw [← eq, List.drop_drop, Nat.add_sub_of_le ok]

end FormalEVM.IR.Checked.Cursor

/-- Replay a closed byte certificate using proven jump destinations and
    cursor equality. Only unfold the structural checks in the given list. -/
macro "verify_regions " jumps:ident " using " defs:ident,* : tactic =>
  `(tactic| (
    simp only [$[$defs:ident],*, $jumps:ident, FormalEVM.IR.Checked.Cursor.check_eq,
      FormalEVM.IR.Checked.Cursor.sees_eq]
    decide +kernel))

/-- Use a proven suffix for deep offsets. Checks before the suffix are
    unchanged. Jump targets always refer to the complete runtime. -/
macro "verify_regions " jumps:ident " from " anchor:ident " using " defs:ident,* : tactic =>
  `(tactic| (
    simp (disch := decide +kernel) only [$[$defs:ident],*, $jumps:ident,
      FormalEVM.IR.Checked.Cursor.check_eq, FormalEVM.IR.Checked.Cursor.check,
      FormalEVM.IR.Checked.Cursor.sees_eq,
      FormalEVM.IR.Checked.Cursor.window_eq $anchor:ident]
    decide +kernel))
