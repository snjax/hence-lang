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

/-- Recognize exactly one word. Anything else is rejected, never guessed. -/
def Mem.toWord : Mem → Option W
  | [⟨.word w,0,32⟩] => some w
  | [⟨.buf b,off,32⟩] => some (.word b off)
  | [⟨.zero,_,32⟩] => some (.lit 0)
  | _ => none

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

theorem Mem.toWord_den {ρ : Val} {m : Mem} {w : W} (h : m.toWord = some w) :
    m.den ρ = write 32 (W.den ρ w) := by
  unfold toWord at h
  split at h <;> cases h
  · simp only [den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den]
    have := slice_all (write 32 (W.den ρ w))
    rwa [write_length] at this
  · simp only [den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den,W.den]
    rw [← read_slice,write_read _ _ (slice_length _ _ _)]
  · simp only [den,List.flatMap_cons,List.flatMap_nil,List.append_nil,Chunk.den,Src.den,W.den,slice_nil]
    decide

theorem Mem.toWord_read {ρ : Val} (wf : ρ.WF) {m : Mem} {w : W} (h : m.toWord = some w) :
    read 32 (m.den ρ) = W.den ρ w := by
  rw [toWord_den h,read_write]
  exact Nat.mod_eq_of_lt (W.den_lt wf w)

/-- Split a hash preimage into whole words. -/
def Mem.toArgs : Nat → Mem → Option W
  | 0, [] => some .nil
  | 0, _ :: _ => none
  | n+1, m => do
    let w ← (m.take 32).toWord
    let rest ← toArgs n (m.drop 32)
    return .cons w rest

theorem Mem.toArgs_den {ρ : Val} {n : Nat} {m : Mem} {w : W}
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
    rw [W.bytes,ih hb,← toWord_den ha,take_den,drop_den,List.take_append_drop]

end Hence.Core.Exec
