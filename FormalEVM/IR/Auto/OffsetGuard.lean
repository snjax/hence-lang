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

def guardedAsAt (guarded : Bool) (ack : Bool) (c : Bytes) (p : Bucket.Plan) (labels : List Nat)
    (tag size : Nat) (tr : WidthGuard.Trace) :=
  p.methods.any fun m =>
    let first := Bucket.body m.pc size
    let atPC := endPC first tr.tests
    decide (m.tag = tag) && gate c m.pc size (GatedBucket.rejectPC p guarded) &&
    widths c (GatedBucket.rejectPC p guarded) tr.tests first &&
    ((test c atPC [.lit 1 1,.op 95,.op 93] && flow c labels true ack tr.flow (atPC+4)) ||
     (test c atPC [.op 95,.op 95,.op 93] && flow c labels false ack tr.flow (atPC+3)) ||
     (tr.flow.forcesWrite && flow c labels false ack tr.flow atPC))

theorem guardedAsAt_eq (guarded : Bool) (ack : Bool) : WidthGuard.checkAsAt guarded ack = guardedAsAt guarded ack := by
  funext c p labels tag size tr
  simp only [guardedAsAt, WidthGuard.checkAsAt, FrameProof.Flow.guarded, FrameProof.guards, gate_eq, test_eq, widths_eq, flow_eq]

abbrev guardedAs := guardedAsAt true
theorem guardedAs_eq (ack : Bool) : WidthGuard.checkAs ack = guardedAs ack := guardedAsAt_eq true ack

abbrev guarded := guardedAs false
theorem guarded_eq : WidthGuard.check = guarded := guardedAs_eq false

def guardedHeaderAt (guarded : Bool) (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag : Nat)
    (h : Header) (tr : WidthGuard.Trace) :=
  supported h && guardedAsAt guarded (acknowledges h) c p labels tag h.size tr

theorem guardedHeaderAt_eq (guarded : Bool) : WidthGuard.checkHeaderAt guarded = guardedHeaderAt guarded := by
  funext c p labels tag h tr
  rw [WidthGuard.checkHeaderAt, guardedHeaderAt, guardedAsAt_eq]

abbrev guardedHeader := guardedHeaderAt true
theorem guardedHeader_eq : WidthGuard.checkHeader = guardedHeader := guardedHeaderAt_eq true

end FormalEVM.IR.Auto.Offset

macro "verify_guard_paths" : tactic =>
  `(tactic| (
    first
    | rw [FormalEVM.IR.Auto.Offset.guardedHeaderAt_eq]
    | rw [FormalEVM.IR.Auto.Offset.guardedHeader_eq]
    | rw [FormalEVM.IR.Auto.Offset.guarded_eq]
    decide +kernel))
