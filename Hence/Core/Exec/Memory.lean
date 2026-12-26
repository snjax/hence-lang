import Hence.Core.Exec.Term

/-! Symbolic memory with literal offsets. A chunk is a slice of a symbolic
word, of a read-only buffer or of zeros, so byte-precise overlaps are exact
and need no alignment. -/
namespace Hence.Core.Exec
open EVM

inductive Src where
  | word (w : W)
  | buf (b : Buf)
  | zero
  deriving DecidableEq, Repr, Hashable

structure Chunk where
  src : Src
  off : Nat
  len : Nat
  deriving DecidableEq, Repr, Hashable

abbrev Mem := List Chunk

variable [H : Hash]

def Src.den (ρ : Val) : Src → Bytes
  | .word w => write 32 (w.den ρ)
  | .buf b => ρ.buf b
  | .zero => []

def Chunk.den (ρ : Val) (c : Chunk) : Bytes := slice (c.src.den ρ) c.off c.len

def Mem.den (ρ : Val) (m : Mem) : Bytes := m.flatMap (Chunk.den ρ)

def Mem.size (m : Mem) : Nat := (m.map Chunk.len).sum

/-- What a frame hands on when it ends: parts of the memory, or all of a buffer. Nobody knows how long that is. -/
inductive Out where
  | parts (m : Mem)
  | whole (b : Buf)
  deriving DecidableEq, Repr, Hashable

def Out.den (ρ : Val) : Out → Bytes
  | .parts m => m.den ρ
  | .whole b => ρ.buf b

def Out.isEmpty : Out → Bool
  | .parts m => m.isEmpty
  | .whole _ => false

theorem Out.isEmpty_iff {d : Out} : d.isEmpty = true ↔ d = .parts [] := by
  cases d with
  | parts m => cases m <;> simp [isEmpty]
  | whole b => simp [isEmpty]

section Slices
omit H

@[simp] theorem slice_length (xs : Bytes) (off n : Nat) : (slice xs off n).length = n := by
  simp only [slice,List.length_append,List.length_replicate,List.length_take,List.length_drop]
  omega

theorem slice_get (xs : Bytes) (off n i : Nat) :
    (slice xs off n)[i]? = if i < n then some (xs[off+i]?.getD 0) else none := by
  unfold slice
  dsimp only
  rw [List.getElem?_append]
  simp only [List.length_take,List.length_drop]
  split
  · next h =>
    rw [List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop,ite_eq_left (by omega),
      List.getElem?_eq_getElem (by omega)]
    rfl
  · next h =>
    rw [List.getElem?_replicate]
    split
    · rw [ite_eq_left (by omega),List.getElem?_eq_none (by omega)]; rfl
    · rw [ite_eq_right (by omega)]

theorem slice_ext {xs ys : Bytes} {n : Nat} (hx : xs.length = n) (hy : ys.length = n)
    (h : ∀ i, i < n → xs[i]?.getD 0 = ys[i]?.getD 0) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases lt : i < n
  · have e := h i lt
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at e ⊢
    exact congrArg some e
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem slice_take (xs : Bytes) (off n k : Nat) (h : k ≤ n) :
    (slice xs off n).take k = slice xs off k := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take,slice_get,slice_get]
  split <;> first | rfl | (rw [ite_eq_left (by omega)])

theorem slice_drop (xs : Bytes) (off n k : Nat) :
    (slice xs off n).drop k = slice xs (off+k) (n-k) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop,slice_get,slice_get,Nat.add_assoc]
  split <;> split <;> first | rfl | omega

theorem slice_all (xs : Bytes) : slice xs 0 xs.length = xs := by simp [slice]

theorem slice_nil (off n : Nat) : slice [] off n = List.replicate n 0 := by simp [slice]

theorem slice_pad (xs : Bytes) (off n : Nat) :
    slice xs off n = (xs.drop off).take n ++ List.replicate (n - (xs.length-off)) 0 := by
  unfold slice
  simp only [List.length_take,List.length_drop]
  congr 2
  omega

end Slices

@[simp] theorem Chunk.den_length (ρ : Val) (c : Chunk) : (c.den ρ).length = c.len :=
  slice_length _ _ _

theorem Mem.den_length (ρ : Val) (m : Mem) : (m.den ρ).length = m.size := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    simp only [den,size,List.flatMap_cons,List.length_append,Chunk.den_length,List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]

def Mem.take : Nat → Mem → Mem
  | _, [] => []
  | n, c :: m =>
    if n = 0 then [] else
    if c.len ≤ n then c :: take (n-c.len) m else [{c with len := n}]

def Mem.drop : Nat → Mem → Mem
  | _, [] => []
  | n, c :: m =>
    if n = 0 then c :: m else
    if c.len ≤ n then drop (n-c.len) m else {c with off := c.off+n, len := c.len-n} :: m

theorem Mem.take_den (ρ : Val) (n : Nat) (m : Mem) :
    (m.take n).den ρ = (m.den ρ).take n := by
  induction m generalizing n with
  | nil => simp [take,den]
  | cons c m ih =>
    rw [take]
    split
    · next h => subst h; simp [den]
    split
    · next h =>
      simp only [den,List.flatMap_cons] at ih ⊢
      rw [ih,List.take_append,Chunk.den_length,
        List.take_of_length_le (l := c.den ρ) (by rw [Chunk.den_length]; exact h)]
    · next h =>
      simp only [den,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      have le : n ≤ (c.den ρ).length := by rw [Chunk.den_length]; omega
      rw [List.take_append_of_le_length le]
      exact (slice_take (c.src.den ρ) c.off c.len n (by omega)).symm

theorem Mem.drop_den (ρ : Val) (n : Nat) (m : Mem) :
    (m.drop n).den ρ = (m.den ρ).drop n := by
  induction m generalizing n with
  | nil => simp [drop,den]
  | cons c m ih =>
    rw [drop]
    split
    · next h => subst h; rfl
    split
    · next h =>
      simp only [den,List.flatMap_cons] at ih ⊢
      rw [ih,List.drop_append,Chunk.den_length,
        List.drop_eq_nil_of_le (as := c.den ρ) (by rw [Chunk.den_length]; exact h),List.nil_append]
    · next h =>
      simp only [den,List.flatMap_cons]
      rw [List.drop_append_of_le_length (by rw [Chunk.den_length]; omega)]
      congr 1
      exact (slice_drop _ _ _ _).symm

def Mem.zeros (n : Nat) : Mem := if n = 0 then [] else [⟨.zero,0,n⟩]

theorem Mem.zeros_den (ρ : Val) (n : Nat) : (zeros n).den ρ = List.replicate n 0 := by
  unfold zeros
  split
  · next h => subst h; rfl
  · simp [den,Chunk.den,Src.den,slice_nil]

theorem Mem.append_den (ρ : Val) (a b : Mem) : Mem.den ρ (a ++ b) = a.den ρ ++ b.den ρ := by
  simp [den]

/-- The exact counterpart of `EVM.slice`, padded with zeros. -/
def Mem.slice (m : Mem) (off n : Nat) : Mem :=
  (m.drop off).take n ++ zeros (n - (m.size-off))

theorem Mem.slice_den (ρ : Val) (m : Mem) (off n : Nat) :
    (m.slice off n).den ρ = EVM.slice (m.den ρ) off n := by
  rw [slice,append_den,take_den,drop_den,zeros_den,slice_pad,den_length]

/-- Counterpart of `EVM.put` for a nonempty write. -/
def Mem.put (m : Mem) (off : Nat) (d : Mem) : Mem :=
  if d.size = 0 then m else m.slice 0 off ++ d ++ m.drop (off+d.size)

theorem Mem.put_den (ρ : Val) (m : Mem) (off : Nat) (d : Mem) :
    (m.put off d).den ρ = EVM.put (m.den ρ) off (d.den ρ) := by
  have len := den_length ρ d
  unfold put EVM.put
  split
  · next h =>
    rw [h] at len
    rw [List.length_eq_zero_iff.mp len]
    rfl
  · next h =>
    have ne : (d.den ρ).isEmpty = false := by
      cases e : d.den ρ with
      | nil => rw [e] at len; exact absurd len.symm h
      | cons => rfl
    rw [ne,append_den,append_den,slice_den,drop_den,len]
    rfl

/-- MLOAD, KECCAK256, LOG and CALL extend memory without changing it. -/
def Mem.extend (m : Mem) (off n : Nat) : Mem :=
  if n = 0 then m else m ++ zeros (off+n-m.size)

theorem Mem.extend_den (ρ : Val) (m : Mem) (off n : Nat) :
    (m.extend off n).den ρ = EVM.Storage.extend (m.den ρ) off n := by
  unfold extend EVM.Storage.extend
  split
  · next h => rw [ite_eq_left (.inl h)]
  · next h =>
    rw [append_den,zeros_den,den_length]
    split
    · next le =>
      rcases le with e | le
      · exact absurd e h
      · rw [show off+n-m.size = 0 by omega]; simp
    · rfl

omit H in
theorem put_same (m : Bytes) (off n : Nat) (pos : 0 < n) :
    put m off (slice m off n) = EVM.Storage.extend m off n := by
  have len : (slice m off n).length = n := slice_length _ _ _
  have ne : (slice m off n).isEmpty = false := by
    cases e : slice m off n with
    | nil => rw [e] at len; simp at len; omega
    | cons => rfl
  have known : ∀ i, i < m.length → some (m[i]?.getD 0) = m[i]? := fun i h => by
    rw [List.getElem?_eq_getElem h]; rfl
  have none : ∀ i, m.length ≤ i → m[i]? = none := fun i h => List.getElem?_eq_none h
  unfold put EVM.Storage.extend
  rw [ne]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [len]
  by_cases fits : off+n ≤ m.length
  · rw [ite_eq_left (.inr fits)]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_append,List.length_append,slice_length,slice_get,
      List.getElem?_drop,Nat.zero_add]
    by_cases a : i < off
    · rw [ite_eq_left (by omega),ite_eq_left a,ite_eq_left a,known i (by omega)]
    by_cases b : i < off+n
    · rw [ite_eq_left b,ite_eq_right a,ite_eq_left (by omega),show off+(i-off) = i by omega,
        known i (by omega)]
    · rw [ite_eq_right b,show off+n+(i-(off+n)) = i by omega]
  · rw [ite_eq_right (by omega)]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_append,List.length_append,slice_length,slice_get,
      List.getElem?_drop,Nat.zero_add,List.getElem?_replicate]
    by_cases a : i < off
    · rw [ite_eq_left (by omega),ite_eq_left a,ite_eq_left a]
      by_cases c : i < m.length
      · rw [ite_eq_left c,known i c]
      · rw [ite_eq_right c,ite_eq_left (by omega),none i (by omega)]; rfl
    by_cases b : i < off+n
    · rw [ite_eq_left b,ite_eq_right a,ite_eq_left (by omega),show off+(i-off) = i by omega]
      by_cases c : i < m.length
      · rw [ite_eq_left c,known i c]
      · rw [ite_eq_right c,ite_eq_left (by omega),none i (by omega)]; rfl
    · rw [ite_eq_right b,none _ (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

/-! ### Words -/

section Words
omit H

theorem write_append (m n x : Nat) : write (m+n) x = write m (x/256^n) ++ write n x := by
  induction m with
  | zero => simp [write]
  | succ m ih =>
    rw [Nat.succ_add,write,write,ih,List.cons_append,Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.add_comm n m]

theorem read_append (n : Nat) (bs zs : Bytes) (h : n ≤ bs.length) :
    read n (bs ++ zs) = read n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [EVM.read,List.cons_append,List.headD_cons,List.tail_cons]
      rw [ih bs (by simpa using h)]

theorem read_zeros (n k : Nat) : read n (List.replicate k 0) = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => have := ih 0; simp only [List.replicate_zero] at this; simp [EVM.read,this]
    | succ k => simp [EVM.read,List.replicate_succ,ih k]

theorem read_pad (n k : Nat) (bs : Bytes) : read n (bs ++ List.replicate k 0) = read n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil =>
      have e := read_zeros (n+1) k
      have z := read_zeros (n+1) 0
      simp only [List.replicate_zero] at z
      rw [List.nil_append,e,z]
    | cons b bs =>
      simp only [EVM.read,List.cons_append,List.headD_cons,List.tail_cons]
      rw [ih]

theorem read_take (n : Nat) (bs : Bytes) : read n (bs.take n) = read n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => cases bs <;> simp [EVM.read,ih]

theorem read_slice (xs : Bytes) (off n : Nat) : read n (slice xs off n) = read n (xs.drop off) := by
  rw [slice_pad,read_pad,read_take]

theorem write_mod (n x : Nat) : write n (x % 256^n) = write n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [write,write,← ih (x % 256^(n+1)),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 (Nat.le_succ n)),ih x]
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    rw [Nat.pow_succ,Nat.mod_mul_right_div_self]
    change x / 256^n % 256 % 256 = x / 256^n % 256
    exact Nat.mod_mod _ _

theorem write_read (n : Nat) (bs : Bytes) (h : bs.length = n) : write n (read n bs) = bs := by
  induction n generalizing bs with
  | zero => rw [List.length_eq_zero_iff.mp h]; rfl
  | succ n ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have small := read_lt n bs
      simp only [EVM.read,write,List.headD_cons,List.tail_cons]
      have top : (b.toNat * 256^n + read n bs) / 256^n = b.toNat := by
        rw [Nat.mul_comm,Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_eq_of_lt small,Nat.add_zero]
      rw [top]
      congr 1
      · exact UInt8.ofNat_toNat
      · rw [← write_mod,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt small]
        exact ih bs (by simpa using h)

end Words

/-- `len` bytes of a word from the byte `off` on, as a number. -/
def W.cut (w : W) (off len : Nat) : W :=
  let x := if off+len = 32 then w else .mkBin .shr (.lit (8*(32-off-len))) w
  if off = 0 then x else .mkBin .and x (.lit (256^len-1))

def Chunk.part (c : Chunk) : Option W :=
  match c.src with
  | .word w => if c.off+c.len ≤ 32 then some (w.cut c.off c.len) else none
  | .buf b => if c.len ≤ 32 then some (W.cut (.word b c.off) 0 c.len) else none
  | .zero => some (.lit 0)

/-- `a` in front of `n` bytes that hold `b`. -/
def W.join (a : W) (n : Nat) (b : W) : W :=
  if a = .lit 0 then b else
  let high := if n = 0 then a else .mkBin .shl (.lit (8*n)) a
  if b = .lit 0 then high else .mkBin .or high b

/-- The number that several pieces make, for not more than 32 bytes. -/
def Mem.glue : Mem → Option W
  | [] => some (.lit 0)
  | c :: m => do return W.join (← c.part) (Mem.size m) (← glue m)

/-- Neighbours that continue each other become one piece again. -/
def Mem.fuse : Mem → Mem
  | [] => []
  | c :: m => match fuse m with
    | d :: r => if c.src = d.src ∧ d.off = c.off+c.len then ⟨c.src,c.off,c.len+d.len⟩ :: r else c :: d :: r
    | [] => [c]

/-- The number in at most 32 bytes. An argument stands at the end of its word, so a piece of a buffer is the end of a word. -/
def Mem.number (m : Mem) : Option W :=
  match fuse m with
  | [⟨.buf b,off,len⟩] => if 32 ≤ off+len ∧ len ≤ 32 then some (W.cut (.word b (off+len-32)) (32-len) len) else (fuse m).glue
  | _ => (fuse m).glue

/-- Exactly one word, whole or in pieces. Everything else is rejected, never guessed. -/
def Mem.toWord (m : Mem) : Option W :=
  match fuse m with
  | [⟨.word w,0,32⟩] => some w
  | [⟨.buf b,off,32⟩] => some (.word b off)
  | [⟨.zero,_,32⟩] => some (.lit 0)
  | m => if m.size = 32 then m.glue else none

section Pieces
omit H

theorem slice_add (xs : Bytes) (off a b : Nat) : slice xs off (a+b) = slice xs off a ++ slice xs (off+a) b := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_append,slice_length,slice_get,slice_get,slice_get]
  by_cases h : i < a
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (by omega)]
  · rw [ite_eq_right h,show off+a+(i-a) = off+i by omega]
    by_cases k : i < a+b
    · rw [ite_eq_left k,ite_eq_left (by omega)]
    · rw [ite_eq_right k,ite_eq_right (by omega)]

theorem read_two (a b : Bytes) : read (a.length+b.length) (a ++ b) = read a.length a * 256^b.length + read b.length b := by
  induction a with
  | nil => simp [EVM.read]
  | cons x a ih =>
    simp only [List.length_cons,List.cons_append,Nat.succ_add,EVM.read,List.headD_cons,List.tail_cons]
    rw [ih,Nat.add_mul,Nat.pow_add,Nat.mul_assoc,Nat.add_assoc]

theorem write_part (x : Nat) {off len : Nat} (h : off+len ≤ 32) :
    slice (write 32 x) off len = write len (x / 256^(32-off-len)) := by
  have e : write 32 x = write off (x/256^(32-off)) ++ (write len (x/256^(32-off-len)) ++ write (32-off-len) x) := by
    rw [← write_append len (32-off-len) x,show len+(32-off-len) = 32-off by omega,← write_append,
      show off+(32-off) = 32 by omega]
  rw [e,slice_pad,List.drop_append_of_le_length (by simp),List.drop_eq_nil_of_le (by simp),List.nil_append,
    List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
  simp only [List.length_append,write_length]
  rw [show len - (off+(len+(32-off-len))-off) = 0 by omega]
  simp

end Pieces

theorem W.cut_den {ρ : Val} (w : W) {off len : Nat} (h : off+len ≤ 32) (small : w.den ρ < 256^32) :
    (w.cut off len).den ρ = w.den ρ / 256^(32-off-len) % 256^len := by
  have shift : (if off+len = 32 then w else .mkBin .shr (.lit (8*(32-off-len))) w).den ρ = w.den ρ / 256^(32-off-len) := by
    split
    · next e => rw [show 32-off-len = 0 by omega,Nat.pow_zero,Nat.div_one]
    · rw [mkBin_den,den,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show _ ≤ 256 by omega) (by decide)),Bin.eval,
        Nat.shiftRight_eq_div_pow,show (256:Nat) = 2^8 from rfl,← Nat.pow_mul]
  unfold cut
  dsimp only
  split
  · next e =>
    subst e
    rw [shift]
    refine (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ?_)).symm
    rw [← Nat.pow_add,show 32-0-len+len = 32 by omega]
    exact small
  · have mask : (256^len-1) % modulus = 256^len-1 := by
      have : 256^len ≤ 256^32 := Nat.pow_le_pow_right (by decide) (by omega)
      have : 0 < 256^len := Nat.pow_pos (by decide)
      exact Nat.mod_eq_of_lt (by change _ < 256^32; omega)
    rw [mkBin_den,shift,den,mask,Bin.eval,show (256:Nat)^len = 2^(8*len) by rw [show (256:Nat) = 2^8 from rfl,← Nat.pow_mul],
      Nat.and_two_pow_sub_one_eq_mod]

/-- The first bytes of a word of a buffer are a number of the buffer. -/
theorem W.word_cut {ρ : Val} (wf : ρ.WF) {b : Buf} {off len : Nat} (le : len ≤ 32) :
    (W.cut (.word b off) 0 len).den ρ = read len ((ρ.buf b).drop off) := by
  have small : (W.word b off).den ρ < 256^32 := W.den_lt wf _
  rw [W.cut_den _ (by omega) small,Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
    rw [← Nat.pow_add,show 32-0-len+len = 32 by omega]; exact small))]
  rw [W.den,← read_slice,← read_slice,show (32:Nat) = len+(32-len) by omega,slice_add]
  have two := read_two (slice (ρ.buf b) off len) (slice (ρ.buf b) (off+len) (32-len))
  simp only [slice_length] at two
  rw [two,show len+(32-len)-0-len = 32-len by omega,Nat.mul_comm,
    Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_eq_of_lt (read_lt _ _),Nat.add_zero]

theorem Chunk.part_den {ρ : Val} (wf : ρ.WF) {c : Chunk} {w : W} (h : c.part = some w) :
    w.den ρ = read c.len (c.den ρ) := by
  obtain ⟨src,off,len⟩ := c
  cases src with
  | word x =>
    simp only [part,Option.ite_none_right_eq_some,Option.some.injEq] at h
    obtain ⟨fit,rfl⟩ := h
    rw [W.cut_den x fit (W.den_lt wf x)]
    simp only [den,Src.den]
    rw [write_part _ fit,read_write]
  | buf b =>
    simp only [part,Option.ite_none_right_eq_some,Option.some.injEq] at h
    obtain ⟨le,rfl⟩ := h
    rw [W.word_cut wf le]
    simp only [den,Src.den]
    rw [read_slice]
  | zero =>
    cases h
    simp only [den,Src.den,slice_nil,read_zeros,W.den]
    decide

theorem W.join_den {ρ : Val} {a b : W} {n k : Nat} (fit : k+n ≤ 32) (ha : a.den ρ < 256^k) (hb : b.den ρ < 256^n) :
    (a.join n b).den ρ = a.den ρ * 256^n + b.den ρ := by
  have zero : (W.lit 0).den ρ = 0 := by rw [den]; decide
  have power : (256:Nat)^n = 2^(8*n) := by rw [show (256:Nat) = 2^8 from rfl,← Nat.pow_mul]
  have high : (if n = 0 then a else .mkBin .shl (.lit (8*n)) a).den ρ = a.den ρ * 256^n := by
    split
    · next e => rw [e,Nat.pow_zero,Nat.mul_one]
    · next pos =>
      by_cases all : n = 32
      · have : a.den ρ = 0 := by rw [show k = 0 by omega] at ha; simpa using ha
        rw [mkBin_den,this,Bin.eval]; simp
      · rw [mkBin_den,den,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show _ ≤ 256 by omega) (by decide)),Bin.eval,
          ite_eq_left (by omega),Nat.shiftLeft_eq,← power]
        refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by decide))) ?_)
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) fit
  unfold join
  split
  · next e => rw [e,zero,Nat.zero_mul,Nat.zero_add]
  dsimp only
  split
  · next e => rw [high,e,zero,Nat.add_zero]
  · rw [mkBin_den,high,Bin.eval,power,← Nat.shiftLeft_eq,Nat.shiftLeft_add_eq_or_of_lt (by rwa [← power])]

theorem Mem.glue_den {ρ : Val} (wf : ρ.WF) {m : Mem} {w : W} (le : m.size ≤ 32) (h : m.glue = some w) :
    w.den ρ = read m.size (m.den ρ) := by
  induction m generalizing w with
  | nil => cases h; rw [W.den]; rfl
  | cons c m ih =>
    simp only [glue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    have total : size (c :: m) = c.len + size m := by simp [size]
    rw [total] at le ⊢
    have pa := Chunk.part_den wf ha
    have pb := ih (by omega) hb
    rw [W.join_den le (by rw [pa]; exact read_lt _ _) (by rw [pb]; exact read_lt _ _),pa,pb]
    have two := read_two (c.den ρ) (Mem.den ρ m)
    simp only [Chunk.den_length,den_length] at two
    exact two.symm

theorem Mem.fuse_den (ρ : Val) (m : Mem) : (fuse m).den ρ = m.den ρ := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    rw [fuse]
    split
    · next d r e =>
      rw [e] at ih
      split
      · next both =>
        simp only [den,List.flatMap_cons] at ih ⊢
        rw [← ih,← List.append_assoc]
        congr 1
        simp only [Chunk.den]
        rw [slice_add,both.1,both.2]
      · simp only [den,List.flatMap_cons] at ih ⊢
        rw [← ih]
    · next e =>
      rw [e] at ih
      simp only [den,List.flatMap_cons] at ih ⊢
      rw [← ih]

/-- The last bytes of a word of a buffer are a number of the buffer. -/
theorem W.word_tail {ρ : Val} (wf : ρ.WF) {b : Buf} {off len : Nat} (le : len ≤ 32) :
    (W.cut (.word b off) (32-len) len).den ρ = read len ((ρ.buf b).drop (off+(32-len))) := by
  rw [W.cut_den _ (by omega) (W.den_lt wf _),show 32-(32-len)-len = 0 by omega,Nat.pow_zero,Nat.div_one]
  rw [W.den,← read_slice,← read_slice]
  have two := read_two (slice (ρ.buf b) off (32-len)) (slice (ρ.buf b) (off+(32-len)) len)
  simp only [slice_length] at two
  rw [show (32:Nat) = (32-len)+len by omega,slice_add,Nat.add_sub_cancel,two,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (read_lt _ _)]

theorem Mem.number_den {ρ : Val} (wf : ρ.WF) {m : Mem} {w : W} (le : m.size ≤ 32) (h : m.number = some w) :
    w.den ρ = read m.size (m.den ρ) := by
  have size : (fuse m).size = m.size := by rw [← Mem.den_length ρ,Mem.fuse_den,Mem.den_length]
  have plain (h : (fuse m).glue = some w) : w.den ρ = read m.size (m.den ρ) := by
    rw [glue_den wf (by rw [size]; exact le) h,size,fuse_den]
  unfold number at h
  split at h
  · next b off len e =>
    split at h
    · next fit =>
      cases h
      rw [← size,← fuse_den,e,W.word_tail wf fit.2,show off+len-32+(32-len) = off by omega]
      simp only [Mem.size,den,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,Chunk.den,Src.den]
      rw [read_slice]
    · exact plain h
  · exact plain h

theorem Mem.toWord_den {ρ : Val} (wf : ρ.WF) {m : Mem} {w : W} (h : m.toWord = some w) :
    m.den ρ = write 32 (W.den ρ w) := by
  rw [← fuse_den]
  unfold toWord at h
  split at h
  · next e =>
    cases h
    rw [e]
    simp only [den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den]
    have := slice_all (write 32 (W.den ρ w))
    rwa [write_length] at this
  · next e =>
    cases h
    rw [e]
    simp only [den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den,W.den]
    rw [← read_slice,write_read _ _ (slice_length _ _ _)]
  · next e =>
    cases h
    rw [e]
    simp only [den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den,W.den,slice_nil]
    decide
  · split at h
    · next all =>
      rw [glue_den wf (Nat.le_of_eq all) h,all,write_read _ _ (by rw [den_length,all])]
    · contradiction

theorem Mem.toWord_read {ρ : Val} (wf : ρ.WF) {m : Mem} {w : W} (h : m.toWord = some w) :
    read 32 (m.den ρ) = W.den ρ w := by
  rw [toWord_den wf h,read_write]
  exact Nat.mod_eq_of_lt (W.den_lt wf w)

/-- Split a hash preimage into whole words. -/
def Mem.toArgs : Nat → Mem → Option W
  | 0, [] => some .nil
  | 0, _ :: _ => none
  | n+1, m => do
    let w ← (m.take 32).toWord
    let rest ← toArgs n (m.drop 32)
    return .cons w rest

theorem Mem.toArgs_den {ρ : Val} (wf : ρ.WF) {n : Nat} {m : Mem} {w : W}
    (h : m.toArgs n = some w) : W.bytes ρ w = m.den ρ := by
  induction n generalizing m w with
  | zero =>
    cases m <;> simp only [toArgs,reduceCtorEq] at h
    cases h
    simp [W.bytes,den]
  | succ n ih =>
    simp only [toArgs,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    rw [W.bytes,ih hb,← toWord_den wf ha,take_den,drop_den,List.take_append_drop]


/-! ### Places that are not literals

A compiled contract copies constructor arguments, answers and strings of any length, and what it writes next stands
behind them. So the memory has a first part with literal offsets, and rooms behind it. -/

/-- A part of the memory that begins at `root + lit`. Between the part before it and this one there are `len` bytes of
a buffer from the offset `off` on, and then zeros, unless the room is not `clean`. -/
structure Room where
  root : Option W
  lit : Nat
  buf : Buf := .data
  off : W := .lit 0
  len : W := .lit 0
  clean : Bool := true
  mem : Mem := []
  deriving DecidableEq, Repr, Hashable

/-- A root and a literal distance from it. -/
abbrev MemPos := Option W × Nat

def rootDen (ρ : Val) : Option W → Nat
  | none => 0
  | some w => w.den ρ

def placeDen (ρ : Val) (x : MemPos) : Nat := rootDen ρ x.1 + x.2

/-- The place where the last part ends. The newest room comes first. -/
def lastPos (m : Mem) : List Room → MemPos
  | [] => (none,m.size)
  | r :: _ => (r.root,r.lit+r.mem.size)

omit H in
/-- These bytes stand at `k`. -/
def BytesAt (b : Bytes) (k : Nat) (xs : Bytes) : Prop := ∀ i, i < xs.length → b[k+i]? = xs[i]?

def Rooms (ρ : Val) (m : Mem) (b : Bytes) : List Room → Prop
  | [] => BytesAt b 0 (m.den ρ)
  | r :: rs => Rooms ρ m b rs ∧ placeDen ρ (lastPos m rs) + r.len.den ρ ≤ placeDen ρ (r.root,r.lit) ∧
      BytesAt b (placeDen ρ (lastPos m rs)) (slice (ρ.buf r.buf) (r.off.den ρ) (r.len.den ρ)) ∧
      (r.clean = true → ∀ i, placeDen ρ (lastPos m rs) + r.len.den ρ ≤ i → i < placeDen ρ (r.root,r.lit) → b[i]? = some 0) ∧
      BytesAt b (placeDen ρ (r.root,r.lit)) (r.mem.den ρ)

/-- What the symbolic memory says about the bytes. If it is `loose`, then something unknown follows. -/
structure Lay (ρ : Val) (m : Mem) (hs : List Room) (loose : Bool) (b : Bytes) : Prop where
  rooms : Rooms ρ m b hs
  size : placeDen ρ (lastPos m hs) ≤ b.length
  whole : loose = false → b.length = placeDen ρ (lastPos m hs)

omit H in
theorem BytesAt.eq {b xs : Bytes} (h : BytesAt b 0 xs) (len : b.length = xs.length) : b = xs := by
  apply List.ext_getElem?
  intro i
  by_cases lt : i < xs.length
  · rw [← h i lt,Nat.zero_add]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

omit H in
theorem BytesAt.self (b : Bytes) : BytesAt b 0 b := fun i _ => by rw [Nat.zero_add]

/-- Without rooms the memory is known exactly. -/
theorem Lay.flat {ρ : Val} {m : Mem} {b : Bytes} (h : Lay ρ m [] false b) : b = m.den ρ :=
  BytesAt.eq h.rooms (by rw [h.whole rfl,Mem.den_length]; exact Nat.zero_add _)

theorem Lay.of {ρ : Val} {m : Mem} {b : Bytes} (h : b = m.den ρ) : Lay ρ m [] false b := by
  subst h
  have len : placeDen ρ (lastPos m []) = (m.den ρ).length := by rw [Mem.den_length]; exact Nat.zero_add _
  exact ⟨BytesAt.self _,Nat.le_of_eq len,fun _ => len.symm⟩

end Hence.Core.Exec
