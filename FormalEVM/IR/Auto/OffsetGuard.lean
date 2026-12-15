import FormalEVM.IR.Auto.OffsetFlow
import FormalEVM.IR.Auto.Narrow

namespace FormalEVM.IR.Auto.Offset
open EVM DSL.Fixed FrameProof FrameProof.WidthGuard

def widths (c : Bytes) (dst : Nat) : List Test → Nat → Bool
  | [], _ => true
  | t::ts, pc => test c pc [.lit 1 t.offset,.op 53,.lit 1 t.width,.op 28,.lit 1 dst,.op 87] &&
      widths c dst ts (pc+9)

theorem widths_eq (c : Bytes) (dst : Nat) (ts : List Test) (pc : Nat) :
    scan c dst ts pc = widths c dst ts pc := by
  induction ts generalizing pc <;> simp only [scan, Test.scan, widths, test_eq, *]

def guarded (c : Bytes) (p : Bucket.Plan) (labels : List Nat)
    (tag size : Nat) (tr : WidthGuard.Trace) :=
  p.methods.any fun m =>
    let first := Bucket.body m.pc size
    let atPC := endPC first tr.tests
    decide (m.tag = tag) && gate c m.pc size (GatedBucket.rejectPC p) &&
    widths c (GatedBucket.rejectPC p) tr.tests first &&
    ((test c atPC [.lit 1 1,.op 95,.op 93] && flow c labels true tr.flow (atPC+4)) ||
     (test c atPC [.op 95,.op 95,.op 93] && flow c labels false tr.flow (atPC+3)))

theorem guarded_eq : WidthGuard.check = guarded := by
  funext c p labels tag size tr
  simp only [guarded, WidthGuard.check, FrameProof.guards, gate_eq, test_eq, widths_eq, flow_eq]

end FormalEVM.IR.Auto.Offset

macro "verify_guard_paths" : tactic =>
  `(tactic| (rw [FormalEVM.IR.Auto.Offset.guarded_eq]; decide +kernel))
