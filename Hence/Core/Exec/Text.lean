import Hence.Core.Exec.Statement
import Hence.Core.Exec.Memory

/-! Strings as a length and a few words.

A string of at most `N` bytes is determined by its length and `(N+31)/32` words. Storage,
calldata and answers are described by these parts, so a prover never sees the number of the
string itself. Decoding gives back what was encoded. -/
namespace Hence.Core
open EVM Spec

namespace Abi

/-! ### The number of a string -/

theorem pack_concat (bs : List Nat) (b : Nat) : pack (bs ++ [b]) = 256 * pack bs + b + 1 := by
  unfold pack; rw [List.foldl_append]; rfl

theorem pack_unpack (n : Nat) : pack ((unpack n).map (·.toNat)) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [unpack]
    split
    · next z => rw [z]; rfl
    · next nz =>
      rw [List.map_append,List.map_singleton,pack_concat,ih _ (by omega)]
      have : (UInt8.ofNat ((n-1)%256)).toNat = (n-1)%256 := by
        rw [UInt8.toNat_ofNat']; omega
      rw [this]; omega

theorem unpack_inj {n m : Nat} (h : unpack n = unpack m) : n = m := by
  rw [← pack_unpack n,h,pack_unpack]

theorem packed_succ (n : Nat) : packed (n+1) = packed n + 256^(n+1) := by
  unfold packed; rw [List.range_succ,List.foldl_append]; rfl

theorem packed_step (n : Nat) : packed (n+1) = 256 * packed n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have high := packed_succ (n+1)
    have low := packed_succ n
    rw [Nat.pow_succ] at high
    omega

theorem packed_le {n m : Nat} (h : n ≤ m) : packed n ≤ packed m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [packed_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- The numbers of the strings with a given length follow each other. -/
theorem unpack_length (n : Nat) : n < packed (unpack n).length ∧ ∀ k, (unpack n).length = k+1 → packed k ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [unpack]
    split
    · next z => rw [z]; exact ⟨by decide,nofun⟩
    · next nz =>
      have ⟨high,low⟩ := ih ((n-1)/256) (by omega)
      rw [List.length_append,List.length_singleton]
      refine ⟨by rw [packed_step]; omega,fun k e => ?_⟩
      cases k with
      | zero => change 1 ≤ n; omega
      | succ k => have := low k (by omega); rw [packed_step]; omega

theorem packed_iff (n most : Nat) : n < packed most ↔ (unpack n).length ≤ most := by
  have ⟨high,low⟩ := unpack_length n
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨k,e⟩ : ∃ k, (unpack n).length = k+1 := ⟨(unpack n).length-1,by omega⟩
    have := low k e
    have := packed_le (n := most) (m := k) (by omega)
    omega
  · exact fun h => Nat.lt_of_lt_of_le high (packed_le h)

/-! ### Its words -/

theorem read_take_less (m k : Nat) (bs : Bytes) :
    read m (bs.take k) = read m bs / 256^(m-k) * 256^(m-k) := by
  by_cases h : m ≤ k
  · rw [Nat.sub_eq_zero_of_le h,Nat.pow_zero,Nat.div_one,Nat.mul_one,← Exec.read_take,List.take_take,Nat.min_eq_left h,Exec.read_take]
  · obtain ⟨d,rfl⟩ : ∃ d, m = k+d := ⟨m-k,by omega⟩
    rw [Nat.add_sub_cancel_left,read_split,read_split k d bs,Exec.read_take,
      Nat.add_comm (read k bs * 256^d) (read d (bs.drop k)),Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt (read_lt _ _),Nat.zero_add,
      List.drop_eq_nil_of_le (List.length_take_le _ _)]
    have := Exec.read_zeros d 0
    rw [List.replicate_zero] at this
    rw [this,Nat.add_zero]

/-- The first `k` words of these bytes, zeros behind their end. -/
def chunks : Nat → Bytes → Bytes
  | 0, _ => []
  | k+1, bs => write 32 (read 32 bs) ++ chunks k (bs.drop 32)

theorem write_read_front (bs : Bytes) : write 32 (read 32 bs) = bs.take 32 ++ List.replicate (32-bs.length) 0 := by
  have := Exec.write_read 32 (bs.take 32 ++ List.replicate (32-bs.length) 0) (by simp; omega)
  rw [← this,Exec.read_pad,Exec.read_take]

theorem chunks_eq (k : Nat) (bs : Bytes) (h : bs.length ≤ 32*k) :
    chunks k bs = bs ++ List.replicate (32*k-bs.length) 0 := by
  induction k generalizing bs with
  | zero =>
    have : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rfl
  | succ k ih =>
    rw [chunks,ih _ (by rw [List.length_drop]; omega),write_read_front,List.length_drop]
    by_cases few : bs.length ≤ 32
    · rw [List.drop_eq_nil_of_le few,List.take_of_length_le few,List.nil_append,List.append_assoc,List.replicate_append_replicate]
      congr 2; omega
    · rw [show 32-bs.length = 0 by omega,List.replicate_zero,List.append_nil,← List.append_assoc,List.take_append_drop]
      congr 2; omega

theorem padded_chunks (bs : Bytes) : padded bs = chunks ((bs.length+31)/32) bs := by
  rw [chunks_eq _ _ (by omega),padded]
  congr 2; omega

theorem chunks_congr (k : Nat) (as bs : Bytes) (h : ∀ i, i < k → read 32 (as.drop (32*i)) = read 32 (bs.drop (32*i))) :
    chunks k as = chunks k bs := by
  induction k generalizing as bs with
  | zero => rfl
  | succ k ih =>
    rw [chunks,chunks]
    have first := h 0 (Nat.succ_pos k)
    rw [Nat.mul_zero,List.drop_zero,List.drop_zero] at first
    rw [first]
    refine congrArg (HAppend.hAppend _) (ih _ _ fun i lt => ?_)
    rw [List.drop_drop,List.drop_drop]
    have := h (i+1) (Nat.succ_lt_succ lt)
    rwa [show 32*(i+1) = 32+32*i by omega] at this

theorem text_length (bs : Bytes) : (text bs).length = 32 + 32*((bs.length+31)/32) := by
  rw [text,padded_chunks,chunks_eq _ _ (by omega)]
  simp only [List.length_append,write_length,List.length_replicate]
  omega

end Abi

theorem Abi.inside_iff {args : Bytes} {o : Nat} (h : inside args o = true) :
    o < 2^64 ∧ o + 32 + read 32 (args.drop o) ≤ args.length := of_decide_eq_true h

namespace Piece
open Abi

/-- The type of a string bounds its length and nothing else. -/
theorem has_text (most v : Nat) : (Ty.text most).has v = decide (Piece.length.of v ≤ most) := by
  unfold Ty.has Ty.bound
  exact decide_eq_decide.mpr (packed_iff v most)

theorem word_lt (i v : Nat) : (Piece.word i).of v < 2^256 := by
  have := read_lt 32 ((unpack v).drop (32*i))
  rwa [show (256:Nat)^32 = 2^256 by rw [show 256 = 2^8 from rfl,← Nat.pow_mul]] at this

/-- Zero is the empty string. -/
theorem of_zero (p : Piece) : p.of 0 = 0 := by
  have none_ : unpack 0 = [] := by rw [unpack]; rfl
  cases p with
  | whole | lane _ _ | compact | spill | limbLow | limbHigh => rfl
  | length => change (unpack 0).length = 0; rw [none_]; rfl
  | word i =>
    change read 32 ((unpack 0).drop _) = 0
    rw [none_,List.drop_nil]
    exact Exec.read_zeros 32 0
  | head =>
    change (if (unpack 0).length < 32 then read 32 (unpack 0) + 2*(unpack 0).length else _) = 0
    rw [none_,if_pos (by decide)]
    exact Exec.read_zeros 32 0
  | long => rfl

theorem keys_lane (i w : Nat) (ks : List Nat) : (Piece.lane i w).keys ks = [i] := rfl
theorem at_lane (i w : Nat) (ks : List Nat) (v : Nat) : (Piece.lane i w).at ks v = v := rfl
theorem keys_compact (ks : List Nat) : Piece.compact.keys ks = ks := rfl
theorem keys_spill (ks : List Nat) : Piece.spill.keys ks = ks := rfl
theorem keys_limbLow (ks : List Nat) : Piece.limbLow.keys ks = ks := rfl
theorem keys_limbHigh (ks : List Nat) : Piece.limbHigh.keys ks = ks := rfl
theorem at_compact (ks : List Nat) (v : Nat) : Piece.compact.at ks v = Piece.compact.of v := rfl
theorem at_spill (ks : List Nat) (v : Nat) : Piece.spill.at ks v = Piece.spill.of v := rfl
theorem at_limbLow (ks : List Nat) (v : Nat) : Piece.limbLow.at ks v = Piece.limbLow.of v := rfl
theorem at_limbHigh (ks : List Nat) (v : Nat) : Piece.limbHigh.at ks v = Piece.limbHigh.of v := rfl
theorem keys_whole (ks : List Nat) : Piece.whole.keys ks = ks := rfl
theorem keys_length (ks : List Nat) : Piece.length.keys ks = ks := rfl
theorem keys_word (i : Nat) (ks : List Nat) : (Piece.word i).keys ks = ks := rfl
theorem keys_head (ks : List Nat) : Piece.head.keys ks = ks := rfl
theorem at_whole (ks : List Nat) (v : Nat) : Piece.whole.at ks v = Piece.whole.of v := rfl
theorem at_length (ks : List Nat) (v : Nat) : Piece.length.at ks v = Piece.length.of v := rfl
theorem at_word (i : Nat) (ks : List Nat) (v : Nat) : (Piece.word i).at ks v = (Piece.word i).of v := rfl
theorem at_head (ks : List Nat) (v : Nat) : Piece.head.at ks v = Piece.head.of v := rfl

/-- A key is either inherited from the cell or fixed by a lane. -/
theorem keys_sub (p : Piece) {ks : List Nat} {k : Nat} (m : k ∈ p.keys ks) :
    k ∈ ks ∨ ∃ w, p = .lane k w := by
  cases p with
  | long => exact .inl (List.dropLast_subset _ m)
  | lane i w => exact .inr ⟨w, by rw [List.mem_singleton.mp (show k ∈ [i] from m)]⟩
  | _ => exact .inl m

theorem at_zero (p : Piece) (ks : List Nat) : p.at ks 0 = 0 := by
  cases p with
  | long =>
    have none_ : unpack 0 = [] := by rw [unpack]; rfl
    change (if (unpack 0).length < 32 then 0 else _) = 0
    rw [none_,if_pos (by decide)]
  | lane _ _ | compact | spill | limbLow | limbHigh => rfl
  | whole => exact of_zero .whole
  | length => exact of_zero .length
  | word i => exact of_zero (.word i)
  | head => exact of_zero .head

/-- The slot of a string in the form of Solidity, from its length and its first word. -/
theorem head_eq (v : Nat) : Piece.head.of v =
    if Piece.length.of v < 32 then (Piece.word 0).of v + 2 * Piece.length.of v else 2 * Piece.length.of v + 1 := rfl

/-- Two strings are equal if their lengths and all their words are. -/
theorem text_eq {k v w : Nat} (hv : Piece.length.of v ≤ 32*k) (hw : Piece.length.of w ≤ 32*k) :
    v = w ↔ Piece.length.of v = Piece.length.of w ∧ ∀ i, i < k → (Piece.word i).of v = (Piece.word i).of w := by
  refine ⟨fun h => by rw [h]; exact ⟨rfl,fun _ _ => rfl⟩,fun ⟨len,each⟩ => unpack_inj ?_⟩
  have same := chunks_congr k (unpack v) (unpack w) each
  have len : (unpack v).length = (unpack w).length := len
  rw [chunks_eq k _ hv,chunks_eq k _ hw,len] at same
  exact List.append_cancel_right same

/-- The last byte of a word. -/
theorem read_last : ∀ (n : Nat) (bs : Bytes), read (n+1) bs % 256 = ((bs.drop n).headD 0).toNat
  | 0, bs => by
    show ((bs.headD 0).toNat * 256^0 + read 0 bs.tail) % 256 = _
    rw [Nat.pow_zero,Nat.mul_one,show read 0 bs.tail = 0 from rfl,Nat.add_zero,List.drop_zero]
    exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)
  | n+1, bs => by
    show ((bs.headD 0).toNat * 256^(n+1) + read (n+1) bs.tail) % 256 = _
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.add_comm,Nat.add_mul_mod_self_right,read_last n bs.tail]
    cases bs <;> simp

/-- The first word of a string that fits its slot ends with a zero byte. -/
theorem word_zero_low {v : Nat} (short : Piece.length.of v < 32) : (Piece.word 0).of v % 256 = 0 := by
  change read 32 ((unpack v).drop (32*0)) % 256 = 0
  rw [read_last,List.drop_drop,List.drop_eq_nil_of_le (by change (unpack v).length < 32 at short; omega)]
  rfl

/-- The same, as a fact for the engine. -/
theorem head_low (v : Nat) : 32 ≤ Piece.length.of v ∨ (Piece.word 0).of v % 256 = 0 :=
  if h : Piece.length.of v < 32 then .inr (word_zero_low h) else .inl (Nat.le_of_not_lt h)

/-- A string of at most 31 bytes is known from its slot in the form of Solidity. -/
theorem head_inj {v w : Nat} (hv : Piece.length.of v < 32) (hw : Piece.length.of w < 32)
    (h : Piece.head.of v = Piece.head.of w) : v = w := by
  rw [head_eq,head_eq,if_pos hv,if_pos hw] at h
  have a := word_zero_low hv
  have b := word_zero_low hw
  have len : Piece.length.of v = Piece.length.of w := by omega
  refine (text_eq (k := 1) (by omega) (by omega)).mpr ⟨len,fun i lt => ?_⟩
  rw [show i = 0 by omega]
  omega

/-- Word `j` behind the hash: the word of a long string, nothing for one that fits its slot. -/
theorem long_at (ks : List Nat) (j v : Nat) : Piece.long.at (ks ++ [j]) v =
    if Piece.length.of v < 32 then 0 else (Piece.word j).of v := by
  change (if (unpack v).length < 32 then 0 else read 32 ((unpack v).drop (32 * (ks ++ [j]).getLast?.getD 0))) = _
  rw [List.getLast?_concat]
  rfl

theorem long_keys (ks : List Nat) (j : Nat) : Piece.long.keys (ks ++ [j]) = ks := List.dropLast_concat

/-- What the tactics see of a word behind the hash, with the keys of the cell. -/
theorem at_long (ks : List Nat) (v : Nat) : Piece.long.at ks v =
    if Piece.length.of v < 32 then 0 else (Piece.word (ks.getLast?.getD 0)).of v := rfl
theorem keys_long (ks : List Nat) : Piece.long.keys ks = ks.dropLast := rfl

/-- A string is known from its slot in the form of Solidity and, if it is long, from the words behind the hash. -/
theorem head_long_inj {v w k : Nat} (hv : Piece.length.of v ≤ 32*k) (hw : Piece.length.of w ≤ 32*k)
    (head : Piece.head.of v = Piece.head.of w)
    (long : ∀ j, j < k → Piece.long.at [j] v = Piece.long.at [j] w) : v = w := by
  by_cases sv : Piece.length.of v < 32 <;> by_cases sw : Piece.length.of w < 32
  · exact head_inj sv sw head
  · rw [head_eq,head_eq,if_pos sv,if_neg sw] at head
    have := word_zero_low sv
    omega
  · rw [head_eq,head_eq,if_neg sv,if_pos sw] at head
    have := word_zero_low sw
    omega
  · rw [head_eq,head_eq,if_neg sv,if_neg sw] at head
    refine (text_eq hv hw).mpr ⟨by omega,fun i lt => ?_⟩
    have := long i lt
    rw [← List.nil_append [i],long_at,long_at,if_neg sv,if_neg sw] at this
    exact this

/-- The same words, from the first one on. -/
def alike (v w : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | k+1, i => (Piece.word i).of v = (Piece.word i).of w ∧ alike v w k (i+1)

theorem alike_iff (v w k i : Nat) : alike v w k i ↔ ∀ j, j < k → (Piece.word (i+j)).of v = (Piece.word (i+j)).of w := by
  induction k generalizing i with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),fun _ => trivial⟩
  | succ k ih =>
    rw [alike,ih]
    constructor
    · rintro ⟨first,rest⟩ j lt
      cases j with
      | zero => exact first
      | succ j => have := rest j (by omega); rwa [show i+1+j = i+(j+1) by omega] at this
    · intro all
      refine ⟨all 0 (Nat.succ_pos k),fun j lt => ?_⟩
      have := all (j+1) (by omega)
      rwa [show i+(j+1) = i+1+j by omega] at this

/-- Two strings of at most `k` words are equal if their lengths and these words are. -/
theorem equal_iff {v w : Nat} (k : Nat) (hv : Piece.length.of v ≤ 32*k) (hw : Piece.length.of w ≤ 32*k) :
    v = w ↔ Piece.length.of v = Piece.length.of w ∧ alike v w k 0 := by
  rw [text_eq hv hw,alike_iff]
  simp only [Nat.zero_add]

/-- `k` words from word `i` on. -/
def laid : Nat → Nat → Nat → Bytes
  | 0, _, _ => []
  | k+1, i, v => write 32 ((Piece.word i).of v) ++ laid k (i+1) v

theorem laid_chunks (k i v : Nat) : laid k i v = chunks k ((unpack v).drop (32*i)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [laid,chunks,ih,List.drop_drop,Nat.mul_succ]; rfl

/-- A string that is sent out, for one number of words. -/
theorem text_laid {k v : Nat} (h : (Piece.length.of v + 31)/32 = k) :
    text (unpack v) = write 32 (Piece.length.of v) ++ laid k 0 v := by
  subst h
  rw [text,padded_chunks,laid_chunks]; rfl

theorem unpack_textAt (args : Bytes) (o : Nat) :
    unpack (textAt args o) = (args.drop (o+32)).take (read 32 (args.drop o)) := by
  rw [textAt,unpack_pack _ (by simp only [List.mem_map]; rintro _ ⟨b,_,rfl⟩; exact b.toNat_lt),List.map_map]
  conv => rhs; rw [← List.map_id (List.take _ _)]
  refine List.map_congr_left fun b _ => ?_
  exact UInt8.ofNat_toNat

/-- The length of an argument is the word in front of it. -/
theorem length_textAt {args : Bytes} {o : Nat} (h : inside args o = true) :
    Piece.length.of (textAt args o) = read 32 (args.drop o) := by
  have := (of_decide_eq_true h).2
  change (unpack _).length = _
  rw [unpack_textAt,List.length_take,List.length_drop]
  omega

/-- A word whose last `n` bits are cleared. -/
def trimmed (n x : Nat) : Nat := x / 2^n * 2^n

theorem trimmed_lt (n : Nat) {x : Nat} (h : x < 2^256) : trimmed n x < 2^256 :=
  Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) h

/-- No bits trimmed. -/
theorem eq_trimmed {n x y : Nat} (same : x = y) (zero : n = 0) : x = trimmed n y := by
  subst same zero; unfold trimmed; simp

/-- All bits of a word trimmed. -/
theorem trimmed_out {n x : Nat} (bits : 256 ≤ n) (small : x < 2^256) : trimmed n x = 0 := by
  unfold trimmed
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) bits)),Nat.zero_mul]

theorem trimmed_eq {n m x y : Nat} (same : x = y) (small : x < 2^256) (bits : n = m ∨ 256 ≤ n ∧ 256 ≤ m) :
    trimmed n x = trimmed m y := by
  subst same
  rcases bits with rfl | ⟨a,b⟩
  · rfl
  · unfold trimmed
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) a)),
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) b)),Nat.zero_mul,Nat.zero_mul]

/-- A word of an argument is the word of the input without the bytes behind the end. -/
theorem word_textAt (args : Bytes) (o i : Nat) : (Piece.word i).of (textAt args o) =
    trimmed (8*(32-(read 32 (args.drop o)-32*i))) (read 32 (args.drop (o+32+32*i))) := by
  change read 32 ((unpack _).drop _) = _
  rw [unpack_textAt,List.drop_take,read_take_less,List.drop_drop,trimmed,Nat.pow_mul]

/-- The bytes of a known string, as its length and its words. -/
theorem spelled (p : Piece) {n v : Nat} (bs : List Nat)
    (ok : (bs.all (· < 256) && pack bs == n && (match p with
      | .whole | .lane .. => n | .length => bs.length | .word i => read 32 ((bs.map UInt8.ofNat).drop (32*i))
      | .head => if bs.length < 32 then read 32 (bs.map UInt8.ofNat) + 2*bs.length else 2*bs.length + 1
      | .compact | .spill | .limbLow | .limbHigh => p.of n
      | .long => 0) == v) = true) :
    p.of n = v := by
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨small,rfl⟩,rfl⟩ := ok
  cases p with
  | whole | lane _ _ | compact | spill | limbLow | limbHigh => rfl
  | length => change (unpack _).length = _; rw [unpack_pack bs small,List.length_map]
  | word i => change read 32 ((unpack _).drop _) = _; rw [unpack_pack bs small]
  | head =>
    change (if (unpack _).length < 32 then read 32 (unpack _) + 2*(unpack _).length else 2*(unpack _).length + 1) = _
    rw [unpack_pack bs small,List.length_map]
  | long => rfl

end Piece

/-! ### Decoding what was encoded -/

namespace Abi

/-- The bytes that these arguments take. -/
def extent (slots : List Slot) (vs : List Nat) : Nat :=
  32*words slots + (((flat slots).zip vs).map fun (s,v) => (tail s v).length).sum

/-- What the head says about each argument. -/
def fronts (next : Nat) : List (Slot × Nat) → List Nat
  | [] => []
  | (s,v) :: rest => (match s.wire with | .string => next | _ => v) :: fronts (next + (tail s v).length) rest

theorem fronts_length (next : Nat) (xs : List (Slot × Nat)) : (fronts next xs).length = xs.length := by
  induction xs generalizing next with
  | nil => rfl
  | cons x xs ih => rw [fronts,List.length_cons,ih,List.length_cons]

theorem heads_fronts (next : Nat) (xs : List (Slot × Nat)) :
    heads next xs = ((xs.map (·.1)).zip (fronts next xs)).flatMap fun (s,v) => write (32*Wire.words s.wire) (Wire.word s.wire v) := by
  induction xs generalizing next with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,v⟩ := x
    rw [heads,ih,fronts,List.map_cons,List.zip_cons_cons,List.flatMap_cons]
    congr 1
    dsimp only
    cases s.wire <;> rfl

theorem heads_length (next : Nat) (xs : List (Slot × Nat)) :
    (heads next xs).length = 32 * (xs.map fun (s,_) => Wire.words s.wire).sum := by
  induction xs generalizing next with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,v⟩ := x
    rw [heads,List.length_append,ih,List.map_cons,List.sum_cons,Nat.mul_add]
    refine congrArg (· + _) ?_
    dsimp only
    cases s.wire <;> exact write_length _ _

theorem zip_words {ss : List Slot} {vs : List Nat} (same : ss.length = vs.length) :
    ((ss.zip vs).map fun (s,_) => Wire.words s.wire) = ss.map fun s => Wire.words s.wire := by
  have : (ss.zip vs).map (·.1) = ss := List.map_fst_zip (Nat.le_of_eq same)
  conv => rhs; rw [← this,List.map_map]
  rfl

theorem encode_length {slots : List Slot} {vs : List Nat} (same : (flat slots).length = vs.length) :
    (encode slots vs).length = extent slots vs := by
  rw [encode,layout,List.length_append,heads_length,List.length_flatMap,zip_words same]; rfl

/-- One string that stands behind other bytes. -/
theorem text_back (front rest : Bytes) (v : Nat) (small : (front ++ (text (unpack v) ++ rest)).length < 2^64) :
    inside (front ++ (text (unpack v) ++ rest)) front.length = true ∧
      textAt (front ++ (text (unpack v) ++ rest)) front.length = v := by
  have long : (unpack v).length ≤ (text (unpack v)).length - 32 := by rw [text_length]; omega
  have least : 32 ≤ (text (unpack v)).length := by rw [text_length]; omega
  simp only [List.length_append] at small
  have word : read 32 ((front ++ (text (unpack v) ++ rest)).drop front.length) = (unpack v).length := by
    rw [List.drop_left,text,List.append_assoc,Exec.read_append 32 _ _ (by rw [write_length]; exact Nat.le_refl _),read_write]
    refine Nat.mod_eq_of_lt (Nat.lt_trans ?_ (show 2^64 < 256^32 by decide))
    omega
  constructor
  · unfold inside
    rw [word]
    refine decide_eq_true ⟨by omega,?_⟩
    simp only [List.length_append]; omega
  · unfold textAt
    rw [word,← List.drop_drop,List.drop_left,text,List.append_assoc]
    have := List.drop_left (l₁ := write 32 (unpack v).length) (l₂ := padded (unpack v) ++ rest)
    rw [write_length] at this
    rw [this,padded,List.append_assoc,List.take_left,pack_unpack]

/-- Every string is found where the head says. -/
theorem tails_back (xs : List (Slot × Nat)) (front : Bytes)
    (small : (front ++ xs.flatMap fun (s,v) => tail s v).length < 2^64) :
    let args := front ++ xs.flatMap fun (s,v) => tail s v
    (((xs.map (·.1)).zip (fronts front.length xs)).all fun (s,w) =>
      match s.wire with | .string => inside args w | _ => true) = true ∧
    (((xs.map (·.1)).zip (fronts front.length xs)).map fun (s,w) =>
      match s.wire with | .string => textAt args w | _ => w) = xs.map (·.2) := by
  induction xs generalizing front with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨s,v⟩ := x
    have step := ih (front ++ tail s v) (by rw [List.flatMap_cons] at small; rwa [List.append_assoc])
    rw [List.length_append] at step
    dsimp only at step ⊢
    rw [List.append_assoc] at step
    simp only [List.flatMap_cons,List.map_cons,fronts,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at small ⊢
    rw [step.2]
    refine ⟨⟨?_,step.1⟩,?_⟩
    · split
      · next e =>
        have t : tail s v = text (unpack v) := by unfold tail; rw [e]
        rw [t] at small ⊢
        exact (text_back front _ v small).1
      · rfl
    · congr 1
      split
      · next e =>
        have t : tail s v = text (unpack v) := by unfold tail; rw [e]
        rw [t] at small ⊢
        exact (text_back front _ v small).2
      · next other =>
        split
        · next e => exact absurd e other
        · rfl

/-- An accepted string is not longer than its type says. -/
theorem tail_le {s : Slot} {v : Nat} (taken : (Wire.static s.wire || s.ty matches .text _) = true) (ok : s.accepts v = true) :
    (tail s v).length ≤ Slot.reach s := by
  unfold tail Slot.reach
  split
  · next e =>
    rw [e] at taken
    split
    · next most _ ty =>
      unfold Slot.accepts at ok
      rw [ty,Piece.has_text,Bool.and_eq_true] at ok
      have := of_decide_eq_true ok.1
      change (unpack v).length ≤ most at this
      rw [text_length]; omega
    · next no =>
      cases t : s.ty with
      | text most => exact absurd t (no most e)
      | _ => rw [t] at taken; cases taken
  · exact Nat.zero_le _

theorem extent_le {slots : List Slot} {vs : List Nat} (taken : slots.all Slot.taken = true) (ok : accepts slots vs = true) :
    extent slots vs ≤ size slots := by
  unfold accepts at ok
  rw [Bool.and_eq_true] at ok
  have each : ∀ s ∈ flat slots, (Wire.static s.wire || s.ty matches .text _) = true := by
    intro s m
    obtain ⟨t,mt,m⟩ := List.mem_flatMap.mp m
    have here := List.all_eq_true.mp taken _ mt
    rw [(List.mem_replicate.mp m).2]
    unfold Slot.taken Slot.static at here
    dsimp only
    cases a : Wire.static t.wire with
    | true => rfl
    | false => rw [a,Bool.false_or,Bool.and_eq_true] at here; exact here.2
  refine Nat.add_le_add_left ?_ _
  replace ok := ok.2
  generalize flat slots = ss at each ok
  induction ss generalizing vs with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    cases vs with
    | nil => exact Nat.zero_le _
    | cons v vs =>
      rw [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at ok
      rw [List.zip_cons_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add (tail_le (each s List.mem_cons_self) ok.1) (ih (fun s m => each s (List.mem_cons_of_mem _ m)) ok.2)

theorem extent_static {slots : List Slot} (all : slots.all Slot.static = true) (vs : List Nat) :
    extent slots vs = 32*words slots := by
  have all := flat_static all
  have none_ : (((flat slots).zip vs).map fun (s,v) => (tail s v).length).sum = 0 := by
    generalize flat slots = ss at all
    induction ss generalizing vs with
    | nil => rfl
    | cons s ss ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
        rw [List.zip_cons_cons,List.map_cons,List.sum_cons,ih _ fun s m => all s (List.mem_cons_of_mem _ m)]
        have here := all s List.mem_cons_self
        unfold tail
        dsimp only
        split
        · next e => rw [e] at here; cases here
        · rfl
  rw [extent,none_,Nat.add_zero]

end Abi
end Hence.Core
