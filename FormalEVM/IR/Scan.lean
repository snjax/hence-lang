import FormalEVM.IR.Region

namespace FormalEVM.IR.Region
open EVM

/-- Sequential checker for concrete linking. After dropping the prefix once,
    each instruction consumes its opcode and optional payload in place. -/
def scan : Bytes → List Insn → Bool
  | _, [] => true
  | c, .op b :: tail =>
    decide ((c[0]?.getD 0).toNat = b) && scan (c.drop 1) tail
  | c, .lit w v :: tail =>
    decide ((c[0]?.getD 0).toNat = 95+w) &&
    decide (read w (c.drop 1) = v) && scan (c.drop (1+w)) tail

theorem scan_drop (c : Bytes) (pc : Nat) (ops : List Insn) :
    scan (c.drop pc) ops = sees c pc ops := by
  induction ops generalizing pc with
  | nil => rfl
  | cons op tail ih =>
    cases op <;> simp only [scan,List.getElem?_drop,Nat.add_zero,List.drop_drop,ih,sees,Nat.add_assoc]

end FormalEVM.IR.Region
