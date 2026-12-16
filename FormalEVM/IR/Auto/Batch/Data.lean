import FormalEVM.IR.Region.Suffix
import FormalEVM.DSL.Core

namespace FormalEVM.IR.Auto.Batch
open EVM Region

/-- A checked slice of the creation image, independent of any suffix. -/
def site (c : Bytes) (pc : Nat) (ops : List Insn) :=
  decide (pc + span ops ≤ c.length) && sees c pc ops

theorem site.append {c pc ops} (h : site c pc ops = true) (suffix : Bytes) :
    sees (c ++ suffix) pc ops = true :=
  seesAppend suffix (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1) (Bool.and_eq_true_iff.mp h).2

def decodeUsing (f : Bytes → Nat) : Nat → Bytes → List Nat
  | 0, _ => []
  | n+1, bs => f bs :: decodeUsing f n (bs.drop 32)

def decode := decodeUsing (read 32)

/-- Fixed-width decoding cannot observe bytes after the last argument. -/
theorem decodePrefix {n : Nat} {args : Bytes} (suffix : Bytes)
    (full : args.length = 32*n) : decode n (args ++ suffix) = decode n args := by
  induction n generalizing args with
  | zero => rfl
  | succ n ih =>
    have fits : 32 ≤ args.length := by omega
    have tail := ih (args := args.drop 32) (by rw [List.length_drop]; omega)
    unfold decode at *
    rw [decodeUsing,decodeUsing,readAppend suffix fits,List.drop_append_of_le_length fits,tail]

def encode (args : List Nat) := args.flatMap (write 32)

def clean (ts : List DSL.Ty) (args : List Nat) : Bool :=
  ts.length == args.length && (ts.zip args).all fun (t,n) => t.fits n

private theorem fieldAt (f : Bytes → Nat) {i n : Nat} (data : Bytes) (h : i < n) :
    (decodeUsing f n data)[i]?.getD 0 = f (data.drop (32*i)) := by
  induction i generalizing data n with
  | zero =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n => simp only [decodeUsing,List.getElem?_cons_zero,Option.getD_some,Nat.mul_zero,List.drop_zero]
  | succ i ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n =>
      simp only [decodeUsing, List.getElem?_cons_succ, ih (n:=n) (data:=data.drop 32) (Nat.lt_of_succ_lt_succ h),
        List.drop_drop]
      rw [Nat.mul_succ,Nat.add_comm 32]

theorem decodeAt {i n : Nat} (data : Bytes) (h : i < n) :
    (decode n data)[i]?.getD 0 = read 32 (data.drop (32*i)) :=
  fieldAt (read 32) data h

theorem encode_length (args : List Nat) : (encode args).length = 32*args.length := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    change (write 32 x ++ encode xs).length = _
    rw [List.length_append,write_length,ih,List.length_cons]; omega

theorem clean_cons {t ts x xs} : clean (t::ts) (x::xs) = (t.fits x && clean ts xs) := by
  simp [clean, Bool.and_left_comm]

theorem roundtrip {ts : List DSL.Ty} {args : List Nat}
    (h : clean ts args = true) : decode ts.length (encode args) = args := by
  induction ts generalizing args with
  | nil => cases args <;> simp_all [clean,decode,decodeUsing]
  | cons t ts ih =>
    cases args with
    | nil => simp [clean] at h
    | cons x xs =>
      obtain ⟨word,tail⟩ := Bool.and_eq_true_iff.mp (clean_cons ▸ h : (t.fits x && clean ts xs) = true)
      have fit : x < 256^32 := by
        cases t <;> simp [DSL.Ty.fits] at word <;> omega
      change decode (ts.length+1) (write 32 x ++ encode xs) = _
      rw [decode, decodeUsing, readAppend _ (by simp), read_write, Nat.mod_eq_of_lt fit,
        List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp),
        List.nil_append]
      exact congrArg (x :: ·) (ih tail)

end FormalEVM.IR.Auto.Batch
