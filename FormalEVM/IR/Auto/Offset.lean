import FormalEVM.IR.Auto.ReadTable
import FormalEVM.IR.Checked.Gates

/-! Share suffixes among independent checks of a large runtime. A conservative
fallback keeps the equality valid even for PCs beyond the EIP-170 code limit. -/
namespace FormalEVM.IR.Auto.Offset
open EVM DSL.Fixed WP Surface Checked.Cursor

def pages : Nat → Bytes → List Bytes
  | 0, _ => []
  | n+1, c => c :: pages n (c.drop 64)

private theorem page (n i : Nat) (c : Bytes) (lt : i < n) :
    (pages n c)[i]?.getD [] = c.drop (64 * i) := by
  induction n generalizing i c with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [pages]
    | succ i =>
      simp only [pages,List.getElem?_cons_succ,ih i _ (by omega),List.drop_drop]
      congr 1
      omega

def suffix (c : Bytes) (pc : Nat) : Bytes :=
  if pc / 64 < 384 then ((pages 384 c)[pc / 64]?.getD []).drop (pc % 64)
  else c.drop pc

theorem suffix_eq (c : Bytes) (pc : Nat) : suffix c pc = c.drop pc := by
  unfold suffix
  split
  next h => rw [page _ _ _ h,List.drop_drop,Nat.div_add_mod]
  rfl

def test (c : Bytes) (pc : Nat) (ops : List Region.Insn) := sees (suffix c pc) ops

theorem test_eq (c : Bytes) (pc : Nat) (ops : List Region.Insn) :
    Region.sees c pc ops = test c pc ops := by rw [test,suffix_eq,sees_eq]

def gate (c : Bytes) (pc n dst : Nat) := Bucket.gate (suffix c pc) 0 n dst

theorem gate_eq (c : Bytes) (pc n dst : Nat) :
    Bucket.gate c pc n dst = gate c pc n dst := by rw [gate,suffix_eq,gate_drop]

def entry (guarded : Bool) (c : Bytes) (p : Bucket.Plan) (m : Bucket.Method) (size : Nat) :=
  if guarded then gate c m.pc size (GatedBucket.rejectPC p)
  else if Packed.active p then decide (Packed.argSize p (m.tag % Packed.divisor p) = size)
  else gate c m.pc size (GatedBucket.rejectPC p false)

theorem entry_eq (guarded : Bool) (c : Bytes) (p : Bucket.Plan) (m : Bucket.Method) (size : Nat) :
    FixedEntry.gate guarded c p m size = entry guarded c p m size := by
  simp only [entry,FixedEntry.gate,gate_eq]

def trace (c : Bytes) (labels : List Nat) : Trace → Nat → Bool
  | .next op tail, pc => test c pc [op.insn] && trace c labels tail (pc+op.bytes)
  | .go d tail, pc => test c pc [.op 86] && decide (d ∈ labels) && trace c labels tail d
  | .branch d no yes, pc => test c pc [.op 87] && decide (d ∈ labels) &&
      trace c labels no (pc+1) && trace c labels yes d
  | .word, pc => test c pc [.op 0x5f,.op 0x52,.lit 1 32,.op 0x5f,.op 0xf3] ||
      test c pc [.op 95,.op 82,.op 89,.op 95,.op 243]
  | .revert, pc => test c pc [.op 91,.op 95,.op 95,.op 253] && decide (pc ∈ labels)

theorem trace_eq (c : Bytes) (labels : List Nat) (t : Trace) (pc : Nat) :
    t.check c labels pc = trace c labels t pc := by
  induction t generalizing pc <;> simp only [Trace.check, trace, wordReturn, shortReply, test_eq, *]

def readsAt (guarded : Bool) (c : Bytes) (p : Bucket.Plan) (labels : List Nat) :
    List (FieldRead σ) → List Nat → List Trace → Bool
  | [], [], [] => true
  | r::rs, tag::tags, t::ts =>
    let size := r.endpoint.header.size
    p.methods.any (fun m => decide (m.tag = tag) &&
      entry guarded c p m size &&
      trace c labels t (Bucket.body m.pc size)) &&
    readsAt guarded c p labels rs tags ts
  | _, _, _ => false

abbrev reads {σ : Type} := @readsAt σ true

theorem reads_eq (guarded : Bool) (c : Bytes) (p : Bucket.Plan) (labels : List Nat)
    (rs : List (FieldRead σ)) (tags : List Nat) (ts : List Trace) :
    Surface.checkAt guarded c p labels rs tags ts = readsAt guarded c p labels rs tags ts := by
  induction rs generalizing tags ts <;> cases tags <;> cases ts <;>
    simp only [Surface.checkAt,readsAt,entry_eq,trace_eq, *]

end FormalEVM.IR.Auto.Offset

macro "verify_read_paths" : tactic =>
  `(tactic| (try unfold FormalEVM.IR.Auto.Surface.check
             rw [FormalEVM.IR.Auto.Offset.reads_eq]
             decide +kernel))
