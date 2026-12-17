import FormalEVM.IR.Auto.OffsetCalc
import FormalEVM.IR.Auto.Remote.Sequence.Link
import FormalEVM.IR.Auto.OffsetFlow
import FormalEVM.IR.Auto.Remote.Offset

/-! The endpoint must have a non-view header and acquire the guard.
    Byte comparisons use memoized 64-byte pages of the exact linked image. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed
set_option maxHeartbeats 1600000

def Semantics (pre : σ → Storage.State → Prop) (encode : σ → List Nat)
    (d : Endpoint σ) (t : Trace) :=
  d.header.view = false ∧ Implements pre encode d t

theorem certify {σ : Type} {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ts : List Trace} {ds : List (Endpoint σ)}
    {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (bytes : verifyWith check c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (Semantics pre encode) (pick ds indices) ts) :
    (pick ds indices).length = indices.length ∧ ∀ d ∈ pick ds indices, Linked c p pre encode d := by
  apply certifyWith check ok scan wire count bytes proofs
  intro d tag t h m s id checked imp
  exact link h m s id imp.1 checked imp.2

open Offset

def fast (c : Bytes) (labels : List Nat) : Trace → Nat → Bool
  | .log k tail, pc => decide (k ≤ 4) && test c pc [.op (160+k)] &&
      fast c labels tail (pc+1)
  | .op inst tail, pc => emitOp c labels pc inst && fast c labels tail (inst.after pc)
  | .branch d no yes, pc => test c pc [.op 87] && decide (d ∈ labels) &&
      fast c labels no (pc+1) && fast c labels yes d
  | .msize tail, pc => test c pc [.op 89] && fast c labels tail (pc+1)
  | .self tail, pc => test c pc [.op 48] && fast c labels tail (pc+1)
  | .word _ tail, pc => test c pc [.op 82] && fast c labels tail (pc+1)
  | .mstore tail, pc => test c pc [.op 82] && fast c labels tail (pc+1)
  | .mload tail, pc | .boundedLoad _ tail, pc => test c pc [.op 81] && fast c labels tail (pc+1)
  | .direct d tail, pc =>
      let ret := World.Execution.StaticRead.Resume.after pc false
      checkedRead c labels pc d (.direct ret false) && fast c labels tail ret
  | .invoke d ret tail, pc => readCall c labels pc d ret && fast c labels tail ret
  | .kernel k ret tail, pc => routine k c labels pc ret && fast c labels tail ret
  | .calc binOp reject tail, pc => calculation c labels pc reject binOp &&
      fast c labels tail (Arithmetic.nextPC pc reject binOp)
  | .mul tail, pc => test c pc [.op 2] && fast c labels tail (pc+1)
  | .shl tail, pc => test c pc [.op 27] && fast c labels tail (pc+1)
  | .shr tail, pc => test c pc [.op 28] && fast c labels tail (pc+1)
  | .move mode d ret tail, pc => tokenCall mode c labels pc d ret && fast c labels tail ret
  | .done, pc => test c pc [.op 95,.op 95,.op 93,.op 0]
  | .reply, pc => test c pc [.op 95,.op 95,.op 93,.op 243]
  | .reason, pc => test c pc [.op 253]
  | .revert, pc => test c pc [.op 91,.op 95,.op 95,.op 253]

theorem fast_eq (c : Bytes) (labels : List Nat) (tr : Trace) (pc : Nat) :
    tr.check c labels pc = fast c labels tr pc := by
  induction tr generalizing pc <;>
    simp only [Trace.check, fast, test_eq, emitOp_eq, calculation_eq, routine_eq, readCall_eq, tokenCall_eq, *]

def cached (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat) (t : Trace) :=
  p.methods.any fun m =>
    let atPC := Bucket.body m.pc size
    decide (m.tag = tag) && gate c m.pc size (GatedBucket.rejectPC p) &&
    test c atPC [.lit 1 1,.op 95,.op 93] && fast c labels t (atPC+4)

theorem cached_eq : check = cached := by
  funext c p labels tag size t
  simp only [check, cached, FrameProof.guards, gate_eq, test_eq, fast_eq]

macro "verify_sequence_paths" : tactic =>
  `(tactic| (rw [cached_eq]; decide +kernel))

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
