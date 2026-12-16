import FormalEVM.IR.Auto.QueryLink
import FormalEVM.IR.Auto.OffsetCalc

/-! Use verified suffix sharing for views that call certified kernels.
    The kernel certificate remains bound to the entire deployed code. -/
namespace FormalEVM.IR.Auto.Offset
open EVM FrameProof

def queryPath (c : Bytes) (labels : List Nat) : Query.Trace → Nat → Bool
  | .next op tail, pc => test c pc [op.insn] && queryPath c labels tail (pc+op.bytes)
  | .go d tail, pc => test c pc [.op 86] && decide (d ∈ labels) && queryPath c labels tail d
  | .branch d no yes, pc => test c pc [.op 87] && decide (d ∈ labels) &&
      queryPath c labels no (pc+1) && queryPath c labels yes d
  | .dup n tail, pc => test c pc [.op (n-1+128)] && decide (1 ≤ n ∧ n ≤ 16) &&
      queryPath c labels tail (pc+1)
  | .swap n tail, pc => test c pc [.op (n+143)] && decide (1 ≤ n ∧ n ≤ 16) &&
      queryPath c labels tail (pc+1)
  | .shr tail, pc => test c pc [.op 28] && queryPath c labels tail (pc+1)
  | .clock tail, pc => test c pc [.op 66] && queryPath c labels tail (pc+1)
  | .calc op reject tail, pc => calculation c labels pc reject op &&
      queryPath c labels tail (Arithmetic.nextPC pc reject op)
  | .invoke k ret tail, pc => k.check c labels pc ret && queryPath c labels tail ret
  | .word, pc => test c pc [.op 95,.op 82,.lit 1 32,.op 95,.op 243] ||
      test c pc [.op 95,.op 82,.op 89,.op 95,.op 243]
  | .revert, pc => test c pc [.op 91,.op 95,.op 95,.op 253]

theorem queryPath_eq (c : Bytes) (labels : List Nat) (t : Query.Trace) (pc : Nat) :
    t.check c labels pc = queryPath c labels t pc := by
  induction t generalizing pc <;>
    simp only [Query.Trace.check, queryPath, wordReturn, WP.shortReply, test_eq, calculation_eq, *]

def query (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat) (t : Query.Trace) :=
  p.methods.any fun m =>
    decide (m.tag = tag) && gate c m.pc size (GatedBucket.rejectPC p) &&
    queryPath c labels t (Bucket.body m.pc size)

theorem query_eq : Query.check = query := by
  funext c p labels tag size t
  simp only [query, Query.check, gate_eq, queryPath_eq]

end FormalEVM.IR.Auto.Offset

macro "verify_query_paths" : tactic =>
  `(tactic| (rw [FormalEVM.IR.Auto.Offset.query_eq]; decide +kernel))
