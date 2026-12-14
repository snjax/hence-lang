import FormalEVM.IR.Auto.Remote.Link
import FormalEVM.IR.Auto.OffsetFlow
import FormalEVM.IR.Auto.Remote.Offset

/-! The view flag in a hint is independently matched to the ABI header.
    Byte comparisons use memoized 64-byte pages of the exact linked image. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed
set_option maxHeartbeats 1600000

abbrev Hint := Bool × Trace

def validate (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat) (t : Hint) :=
  check c p labels tag size t.1 t.2

def Semantics (pre : σ → Storage.State → Prop) (encode : σ → List Nat)
    (d : Endpoint σ) (t : Hint) :=
  d.header.view = t.1 ∧ Implements pre encode d t.2

theorem certify {σ : Type} {c : Bytes} {p : Bucket.Plan} {rows : List FixedEntry.Row}
    {labels tags indices : List Nat} {ts : List Hint} {ds : List (Endpoint σ)}
    {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (bytes : verifyWith validate c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations (Semantics pre encode) (pick ds indices) ts) :
    (pick ds indices).length = indices.length ∧ ∀ d ∈ pick ds indices, Linked c p pre encode d := by
  apply certifyWith validate ok scan wire count bytes proofs
  intro d tag t h m s id checked imp
  exact link h m s id (by rw [imp.1]; exact checked) imp.2

open Offset

def arithmetic (c : Bytes) (labels : List Nat) (pc reject : Nat) (op : Checked.Bin) :=
  decide (reject ∈ labels) && test c reject [.op 91,.op 95,.op 95,.op 253] &&
  (Checked.Op.bin op).check (suffix c pc) reject 0 2

theorem arithmetic_eq (c : Bytes) (labels : List Nat) (pc reject : Nat) (op : Checked.Bin) :
    Arithmetic.check c labels pc reject op = arithmetic c labels pc reject op := by
  rw [Arithmetic.check, arithmetic, test_eq, suffix_eq, Checked.Cursor.check_add]

def fast (c : Bytes) (labels : List Nat) : Trace → Nat → Bool
  | .op inst tail, pc => emitOp c labels pc inst && fast c labels tail (inst.after pc)
  | .branch d no yes, pc => test c pc [.op 87] && decide (d ∈ labels) &&
      fast c labels no (pc+1) && fast c labels yes d
  | .self tail, pc => test c pc [.op 48] && fast c labels tail (pc+1)
  | .word _ tail, pc => test c pc [.op 82] && fast c labels tail (pc+1)
  | .mstore tail, pc => test c pc [.op 82] && fast c labels tail (pc+1)
  | .mload tail, pc => test c pc [.op 81] && fast c labels tail (pc+1)
  | .invoke d ret tail, pc => readCall c labels pc d ret && fast c labels tail ret
  | .kernel k ret tail, pc => k.check c labels pc ret && fast c labels tail ret
  | .calc binOp reject tail, pc => arithmetic c labels pc reject binOp &&
      fast c labels tail (Arithmetic.nextPC pc reject binOp)
  | .mul tail, pc => test c pc [.op 2] && fast c labels tail (pc+1)
  | .shl tail, pc => test c pc [.op 27] && fast c labels tail (pc+1)
  | .reply, pc => test c pc [.op 243]
  | .done, pc => test c pc [.op 95,.op 95,.op 93,.op 0]
  | .revert, pc => test c pc [.op 91,.op 95,.op 95,.op 253]

theorem fast_eq (c : Bytes) (labels : List Nat) (tr : Trace) (pc : Nat) :
    tr.check c labels pc = fast c labels tr pc := by
  induction tr generalizing pc <;>
    simp only [Trace.check, fast, test_eq, emitOp_eq, arithmetic_eq, readCall_eq, *]

def cached (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (tag size : Nat) (t : Hint) :=
  p.methods.any fun m =>
    let atPC := Bucket.body m.pc size
    decide (m.tag = tag) && gate c m.pc size (GatedBucket.rejectPC p) &&
    if t.1 then fast c labels t.2 atPC
    else test c atPC [.lit 1 1,.op 95,.op 93] && fast c labels t.2 (atPC+4)

theorem cached_eq : validate = cached := by
  funext c p labels tag size t
  simp only [validate, check, cached, FrameProof.guards, gate_eq, test_eq, fast_eq]

macro "verify_remote_paths" : tactic =>
  `(tactic| (rw [cached_eq]; decide +kernel))

end FormalEVM.IR.Auto.FrameProof.Remote
