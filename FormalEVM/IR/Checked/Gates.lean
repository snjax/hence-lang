import FormalEVM.IR.Checked.Cursor
import FormalEVM.IR.FixedEntry

/-! Check fixed-size method guards in physical order with a single byte cursor.
The linker suggests the order. A permutation proof keeps the public table
independent of the order chosen for code layout. -/
namespace FormalEVM.IR.Checked.Cursor
open EVM FixedEntry

def gates (reject : Nat) : Bytes → Nat → List Row → Bool
  | _, _, [] => true
  | c, base, r::rs =>
    let pc := r.1.pc
    let tail := c.drop (pc-base)
    decide (base ≤ pc) && Bucket.gate tail 0 r.2 reject && gates reject tail pc rs

theorem gate_drop (c : Bytes) (pc n reject : Nat) :
    Bucket.gate c pc n reject = Bucket.gate (c.drop pc) 0 n reject := by
  simp only [Bucket.gate, sees_eq, List.drop_drop, Nat.add_zero, Nat.zero_add]

theorem gates_sound {reject : Nat} {c : Bytes} {base : Nat} {rs : List Row}
    (ok : gates reject (c.drop base) base rs = true) :
    rs.all (fun r => Bucket.gate c r.1.pc r.2 reject) = true := by
  induction rs generalizing base with
  | nil => rfl
  | cons r rs ih =>
    simp only [gates,Bool.and_eq_true,decide_eq_true_eq,List.drop_drop] at ok
    obtain ⟨⟨h,guard⟩,rest⟩ := ok
    rw [Nat.add_sub_of_le h] at guard rest
    rw [List.all_cons, Bool.and_eq_true,gate_drop]
    exact ⟨guard,ih rest⟩

theorem reorder {reject : Nat} {c : Bytes} {rows rs : List Row}
    (permutation : rows.Perm rs) (ok : gates reject c 0 rs = true) :
    rows.all (fun r => Bucket.gate c r.1.pc r.2 reject) = true :=
  List.all_eq_true.mpr fun r mem =>
    List.all_eq_true.mp (gates_sound (base:=0) (c:=c) (reject:=reject) (rs:=rs) ok)
      r (permutation.mem_iff.mp mem)

/-- Reuse an existing service certificate when every method has a
    nonzero final selector byte. Avoid normalizing the entire image
    to convert between the two routing modes in the kernel. -/
theorem sized {c : Bytes} {p : Bucket.Plan} {guarded : Bool}
    (h : GatedBucket.check c p false guarded = true) :
    GatedBucket.check c p true guarded = true := by
  have plain := GatedBucket.inactive h
  simp only [GatedBucket.check,GatedBucket.admission,plain,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at h ⊢
  refine ⟨⟨h.1.1,List.all_eq_true.mpr ?_⟩,h.2⟩
  intro m mem
  have plain := List.all_eq_true.mp h.1.2 m mem
  split <;> simp_all only [↓reduceIte,Bool.false_and,Bool.false_eq_true]


end FormalEVM.IR.Checked.Cursor
