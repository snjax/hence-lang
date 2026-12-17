import FormalEVM.IR.Region
import FormalEVM.DSL.Bounded

/-! Certify the dynamic part of an ABI tuple from generated straight-line
    paths. Offsets are independent, including unaligned or shared tails.
    A rejected slice must reach the real rollback arm. Accepted slices
    push the precise length and absolute start, in order, onto the stack. -/
namespace FormalEVM.IR.Auto.Dynamic
open EVM
attribute [local irreducible] EVM.read Storage.run

structure Slice where
  start : Nat
  size : Nat
  deriving Repr, DecidableEq

def Slice.bytes (a : Slice) (bs : Bytes) := (bs.drop a.start).take a.size

/-- Mathematical ABI bounds. The input starts at the tuple, after the selector. -/
def locate (bs : Bytes) (off cap : Nat) : Option Slice :=
  if off < 2^64 then
    let n := read 32 (bs.drop off)
    if n ≤ cap ∧ off + 32 + n ≤ bs.length then some ⟨off + 32,n⟩ else none
  else none

/-- Head position in bytes relative to the tuple, and the field's DSL bound. -/
structure Field where
  pos : Nat
  capacity : Nat
  deriving Repr, DecidableEq

def Field.get (a : Field) (bs : Bytes) :=
  locate bs (read 32 (bs.drop a.pos)) a.capacity

/-- Scalar heads are left for the method. Count their slots when reading offsets. -/
def fields (ps : List DSL.Bounded.Input) (pos : Nat := 0) : List Field :=
  match ps with
  | [] => []
  | .scalar :: rest => fields rest (pos + 32)
  | .text cap :: rest => ⟨pos, cap⟩ :: fields rest (pos + 32)

def stack (bs : Bytes) : List Field → List Nat → Option (List Nat)
  | [], xs => some xs
  | a::as, xs => do
    let b ← a.get bs
    stack bs as (b.size :: (4+b.start) :: xs)

def Outcome (c : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State)
    (stop total : Nat) (result : Option (List Nat)) : Prop :=
  match result with
  | none => ∃ k, ∀ gas, Storage.run c i e gas s = Region.denied s k gas
  | some ys => Storage.Plain c i e {} s total ⟨stop,ys,[]⟩ s

def Checked (c : Bytes) (i : Input) (e : Storage.Env) (s : Storage.State)
    (stop total : Nat) (fields : List Field) (xs : List Nat) : Prop :=
  Outcome c i e s stop total (stack (i.data.drop 4) fields xs)

variable {c : Bytes} {i : Input} {e : Storage.Env} {s : Storage.State}
  {pc stop cost total bad p q r u v w pos cap : Nat} {xs : List Nat} {as : List Field}

theorem done (path : Storage.Plain c i e {} s total ⟨stop,xs,[]⟩ s) :
    Checked c i e s stop total [] xs := path

/-- Composes the three machine checks for one field with any continuation.
    Word arithmetic and right-padded reads appear only in the premises
    produced by the instruction lifter. -/
theorem field
    (path : Storage.Plain c i e {} s cost ⟨pc,xs,[]⟩ s)
    (reject : Region.reject c bad = true)
    (room : xs.length ≤ 1020) (limit : cap < 2^64)
    (offset : Storage.Plain c i e ⟨pc,xs,[]⟩ s u
      ⟨if (read 32 (i.data.drop (4+pos)) >>> 64) = 0 then p else bad,
        read 32 (i.data.drop (4+pos)) :: xs, []⟩ s)
    (size : ∀ d, Storage.Plain c i e ⟨p,d::xs,[]⟩ s v
      ⟨if cap < read 32 (i.data.drop ((4+d) % modulus)) then bad else q,
        read 32 (i.data.drop ((4+d) % modulus)) :: ((4+d) % modulus) :: xs, []⟩ s)
    (endpos : ∀ n o, Storage.Plain c i e ⟨q,n::o::xs,[]⟩ s w
      ⟨if i.data.length < ((n + ((32 + o) % modulus)) % modulus) then bad else r,
        n :: ((32 + o) % modulus) :: xs, []⟩ s)
    (next : ∀ n x, Storage.Plain c i e {} s (cost+u+v+w) ⟨r,n::x::xs,[]⟩ s →
      Checked c i e s stop total as (n::x::xs)) :
    Checked c i e s stop total (⟨pos,cap⟩::as) xs := by
  unfold Checked
  simp only [stack,Field.get,locate,List.drop_drop]
  let d := read 32 (i.data.drop (4+pos))
  have fit : (d >>> 64) = 0 ↔ d < 2^64 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]; omega
  by_cases small : d < 2^64
  · rw [ite_eq_left small]
    rw [ite_eq_left (fit.mpr small)] at offset
    have h := size d
    rw [Nat.mod_eq_of_lt (show 4+d < modulus by unfold modulus; omega)] at h
    let n := read 32 (i.data.drop (4+d))
    by_cases big : cap < n
    · rw [ite_eq_right (fun a => (Nat.not_le_of_gt big) a.1)]
      rw [ite_eq_left big] at h
      exact ⟨_,Region.abort reject (by simp; omega) (Storage.join (Storage.join path offset) h)⟩
    · rw [ite_eq_right big] at h
      have k := endpos n (4+d)
      rw [Nat.mod_eq_of_lt (show 32+(4+d) < modulus by unfold modulus; omega),
          Nat.mod_eq_of_lt (show n+(32+(4+d)) < modulus by unfold modulus; omega)] at k
      by_cases short : i.data.length < n+(32+(4+d))
      · rw [ite_eq_left short] at k
        rw [ite_eq_right (by simp only [List.length_drop]; change ¬ (n ≤ cap ∧ d+32+n ≤ i.data.length-4); omega)]
        exact ⟨_,Region.abort reject (by simp; omega)
          (Storage.join (Storage.join (Storage.join path offset) h) k)⟩
      · rw [ite_eq_right short, show 32+(4+d) = 4+(d+32) by omega] at k
        rw [ite_eq_left (by simp only [List.length_drop]; change n ≤ cap ∧ d+32+n ≤ i.data.length-4; omega)]
        exact next _ _ (Storage.join (Storage.join (Storage.join path offset) h) k)
  · rw [ite_eq_right small]
    rw [ite_eq_right (mt fit.mp small)] at offset
    exact ⟨_,Region.abort reject (by simp; omega) (Storage.join path offset)⟩

end FormalEVM.IR.Auto.Dynamic
