import FormalEVM.IR.Auto.Offset
import FormalEVM.IR.Auto.Arithmetic
import FormalEVM.IR.Auto.Kernel

/-! Share the paged cursor for arithmetic and internal call sites. Only
the local opcode scan is rebased. Continuations, the reject destination,
and the image equality for each kernel still refer to the entire runtime. -/
namespace FormalEVM.IR.Auto.Offset
open EVM FrameProof

def calculation (c : Bytes) (labels : List Nat) (pc reject : Nat) (op : Checked.Bin) :=
  decide (reject ∈ labels) && test c reject [.op 91,.op 95,.op 95,.op 253] &&
    (Checked.Op.bin op).check (suffix c pc) reject 0 2

theorem calculation_eq (c : Bytes) (labels : List Nat) (pc reject : Nat) (op : Checked.Bin) :
    Arithmetic.check c labels pc reject op = calculation c labels pc reject op := by
  rw [Arithmetic.check, calculation, test_eq, suffix_eq, Checked.Cursor.check_add]

def routine (k : Kernel) (c : Bytes) (labels : List Nat) (pc ret : Nat) :=
  decide (pc = k.pc) && decide (ret ∈ labels) &&
    test c k.reject [.op 91,.op 95,.op 95,.op 253] && decide (c = k.code)

theorem routine_eq (k : Kernel) (c : Bytes) (labels : List Nat) (pc ret : Nat) :
    k.check c labels pc ret = routine k c labels pc ret := by
  rw [Kernel.check, routine, test_eq]

end FormalEVM.IR.Auto.Offset
