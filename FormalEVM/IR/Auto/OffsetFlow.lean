import FormalEVM.IR.Auto.OffsetCalc
import FormalEVM.IR.Auto.ActionTable
import FormalEVM.IR.Auto.Offset
import FormalEVM.IR.Auto.ReadMemory

/-! Use the same proved suffix cache for lifted storage and event paths.
Branches and computed addresses always refer to the original image. -/
namespace FormalEVM.IR.Auto.Offset
open EVM DSL.Fixed FrameProof
set_option maxHeartbeats 1000000

def emitOp (c : Bytes) (labels : List Nat) (pc : Nat) (op : EmitOp) :=
  op.check (suffix c pc) labels 0

theorem emitOp_eq (c : Bytes) (labels : List Nat) (pc : Nat) (op : EmitOp) :
    op.check c labels pc = emitOp c labels pc op := by
  cases op <;>
    simp only [emitOp, EmitOp.check, Checked.Cursor.sees_eq, suffix_eq, List.drop_zero]

def emit (c : Bytes) (labels : List Nat) (held ack : Bool) : Emit → Nat → Bool
  | [], pc => test c pc (finishOps held ack)
  | op::ops, pc => emitOp c labels pc op && emit c labels held ack ops (op.after pc)

theorem emit_eq (c : Bytes) (labels : List Nat) (held ack : Bool) (ops : Emit) (pc : Nat) :
    Emit.check c labels held ack ops pc = emit c labels held ack ops pc := by
  induction ops generalizing pc <;> simp only [Emit.check, emit, emitOp_eq, test_eq, *]

mutual
/-- Paths that hash two keys or emit a log can start late in the image.
Use the same suffix lookup for ordinary steps and for both sides of a
conditional exit. Keep absolute PCs for jumps and for the next step. -/
def memory (c : Bytes) (labels : List Nat) (held ack : Bool) : MemoryPath → Nat → Bool
  | [], pc => test c pc (finishOps held ack)
  | .step op :: ops, pc =>
    emitOp c labels pc op && memory c labels held ack ops (op.after pc)
  | .calc op reject :: ops, pc =>
    calculation c labels pc reject op && memory c labels held ack ops (Arithmetic.nextPC pc reject op)
  | .deny d :: ops, pc =>
    test c pc [.op 87] && decide (d ∈ labels) &&
      test c d [.op 91,.op 95,.op 95,.op 253] && memory c labels held ack ops (pc+1)

  | b :: ops, pc =>
    test c pc [.op 87] && memory c labels held ack ops (pc+1) &&
      memoryBranch c labels held ack b
termination_by structural ops _ => ops

def memoryBranch (c : Bytes) (labels : List Nat) (held ack : Bool) : MemoryOp → Bool
  | .branch d yes => decide (d ∈ labels) && memory c labels held ack yes d
  | _ => false
termination_by structural op => op
end

theorem memory_eq (c : Bytes) (labels : List Nat) (held ack : Bool) (ops : MemoryPath) (pc : Nat) :
    MemoryPath.check c labels held ack ops pc = memory c labels held ack ops pc := by
  induction ops using MemoryPath.induct generalizing pc <;>
    simp only [MemoryPath.check, MemoryPath.checkBranch, memory, memoryBranch,
      emitOp_eq, calculation_eq, test_eq, *]

def readMemory (c : Bytes) (labels : List Nat) : Emit → Nat → Bool
  | [], pc => test c pc [.op 95,.op 82,.lit 1 32,.op 95,.op 243]
  | op :: ops, pc =>
    ReadMemory.safe op && emitOp c labels pc op && readMemory c labels ops (op.after pc)

theorem readMemory_eq (c : Bytes) (labels : List Nat) (ops : Emit) (pc : Nat) :
    ReadMemory.check c labels ops pc = readMemory c labels ops pc := by
  induction ops generalizing pc <;>
    simp only [ReadMemory.check, readMemory, wordReturn, emitOp_eq, test_eq, *]

def flow (c : Bytes) (labels : List Nat) (held ack : Bool) : FrameProof.Flow → Nat → Bool
  | .next op tail, pc => test c pc [op.insn] && flow c labels held ack tail (pc+op.bytes)
  | .go d tail, pc => test c pc [.op 86] && decide (d ∈ labels) && flow c labels held ack tail d
  | .branch d no yes, pc => test c pc [.op 87] && decide (d ∈ labels) &&
      flow c labels held ack no (pc+1) && flow c labels held ack yes d
  | .store tail, pc => test c pc [.op 85] && flow c labels held ack tail (pc+1)
  | .xor tail, pc => test c pc [.op 24] && flow c labels held ack tail (pc+1)
  | .clock tail, pc => test c pc [.op 66] && flow c labels held ack tail (pc+1)
  | .pre op tail, pc => emitOp c labels pc op && flow c labels held ack tail (op.after pc)
  | .invoke kernel ret tail, pc => routine kernel c labels pc ret && flow c labels held ack tail ret
  | .calc op reject tail, pc => calculation c labels pc reject op &&
      flow c labels held ack tail (Arithmetic.nextPC pc reject op)
  | .memory ops, pc => memory c labels held ack ops pc
  | .emit ops, pc => emit c labels held ack ops pc
  | .done, pc => test c pc (finishOps held ack)
  | .revert, pc => test c pc [.op 91,.op 95,.op 95,.op 253]

theorem flow_eq (c : Bytes) (labels : List Nat) (held ack : Bool) (t : FrameProof.Flow) (pc : Nat) :
    t.check c labels held ack pc = flow c labels held ack t pc := by
  induction t generalizing pc <;>
    simp only [FrameProof.Flow.check, flow, test_eq, emit_eq, emitOp_eq, memory_eq, calculation_eq, routine_eq, *]

def action (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat) (tr : FrameProof.Flow) :=
  p.methods.any fun m =>
    let atPC := Bucket.body m.pc size
    decide (m.tag = tag) && gate c m.pc size (GatedBucket.rejectPC p) &&
    ((test c atPC [.lit 1 1,.op 95,.op 93] && flow c labels true false tr (atPC+4)) ||
     (test c atPC [.op 95,.op 95,.op 93] && flow c labels false false tr (atPC+3)) ||
     (tr.forcesWrite && flow c labels false false tr atPC))

theorem action_eq (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat)
    (tr : FrameProof.Flow) :
    FrameProof.check c p labels tag size tr = action c p labels tag size tr := by
  simp only [action, FrameProof.check, FrameProof.Flow.guarded, FrameProof.guards, gate_eq, test_eq, flow_eq]

theorem writes_eq (c : Bytes) (p : Bucket.Plan) (labels : List Nat)
    (ds : List (Endpoint σ)) (tags : List Nat) (ts : List FrameProof.Flow) :
    FrameProof.verify c p labels ds tags ts = verifyWith action c p labels ds tags ts := by
  have eq : FrameProof.check = action := by
    funext c p labels tag size tr
    exact action_eq c p labels tag size tr
  rw [FrameProof.verify,eq]

end FormalEVM.IR.Auto.Offset

macro "verify_write_paths" : tactic =>
  `(tactic| (rw [FormalEVM.IR.Auto.Offset.writes_eq]; decide +kernel))
