import Hence.Core.Storage.Chain

/-! What a collision is. One event covers all layouts: our own, and those of Solidity and Vyper.

In our layout two records meet only if the hashes agree in all bits but the lowest ones, and no record can reach a fixed
slot. Solidity and Vyper add to a hash and force no bit. So there a record also takes the slots behind its hash, and it could
reach the slots of the numbers. Nobody knows how to bring this about, but it has to be counted. -/
namespace Hence.Core.Storage
open EVM (Bytes Hash modulus write)

/-- What the storage of a contract has to fear. Records of our own layout have `2^fieldBits` fields. Records behind a hash,
    as Solidity and Vyper have them, take `reach` slots. The `fixed` ranges hold what needs no hash, and the slots where
    mappings and arrays begin. The code holds the keccak of the `named` inputs as constants, so these inputs count as hashed
    from the start, and with the real keccak. -/
structure Risk where
  fieldBits : Nat := 0
  reach : Nat := 0
  fixed : List (Nat × Nat) := []
  named : List Bytes := []
  deriving DecidableEq, Repr

/-- The slot is in one of the fixed ranges. -/
def Risk.Within (R : Risk) (x : Nat) : Prop := ∃ s ∈ R.fixed, s.1 ≤ x ∧ x < s.1 + s.2

/-- What two records of our layout share exactly when some of their fields share a slot. -/
def root (fieldBits h : Nat) : Nat := (2^161 ||| h) >>> fieldBits

/-- Records behind these two hashes have a slot in common. -/
def Risk.Meet (R : Risk) (v w : Nat) : Prop :=
  root R.fieldBits v = root R.fieldBits w ∨ ∃ i < R.reach, ∃ j < R.reach, (v+i) % modulus = (w+j) % modulus

/-- A record behind this hash has a slot in a fixed range. -/
def Risk.Strikes (R : Risk) (v : Nat) : Prop := ∃ i < R.reach, R.Within ((v+i) % modulus)

/-- The bytes begin or end with this slot. -/
def Names (p : Bytes) (x : Nat) : Prop := ∃ key, p = key ++ write 32 x ∨ p = write 32 x ++ key

/-- These bytes are hashed on a way that begins in a fixed range. Other hashes do no harm if they lie in a fixed range, for
    a contract can choose the hash of a name as the place of its numbers, as in ERC-7201. -/
inductive Leads (H : Hash) (R : Risk) (asked : List Bytes) : Bytes → Prop
  | first {p : Bytes} {x : Nat} : p ∈ asked → Names p x → R.Within x → Leads H R asked p
  | behind {p q : Bytes} {i : Nat} : p ∈ asked → Leads H R asked q → i < R.reach → Names p ((H.word q + i) % modulus) →
      Leads H R asked p

/-- Two different preimages among these whose records meet, or a record that reaches a fixed range. -/
def Meets (H : Hash) (R : Risk) (ps : List Bytes) : Prop :=
  (∃ p ∈ ps, ∃ q ∈ ps, p ≠ q ∧ R.Meet (H.word p) (H.word q)) ∨ ∃ p, Leads H R ps p ∧ R.Strikes (H.word p)

/-- The queried preimages and the named ones meet as above, or the hash of a named input is not its keccak. -/
def Collides (H : Hash) (R : Risk) (asked : List Bytes) : Prop :=
  Meets H R (R.named ++ asked) ∨ ∃ b ∈ R.named, H.word b ≠ EVM.keccak b

/-- How many of `2^256` hashes collide at `q` questions. Each named input adds what one more question would add to each
    question. -/
def Risk.cost (R : Risk) (q : Nat) : Nat :=
  q * (q-1) * (2^R.fieldBits + R.reach) + 2 * q * R.named.length * (2^R.fieldBits + R.reach) +
    q * (R.fixed.map fun s => s.2 + R.reach).sum

/-- The risk of two contracts together. -/
def Risk.join (R S : Risk) : Risk :=
  ⟨max R.fieldBits S.fieldBits,max R.reach S.reach,R.fixed ++ S.fixed,R.named ++ S.named⟩

structure Risk.Le (R S : Risk) : Prop where
  bits : R.fieldBits ≤ S.fieldBits
  reach : R.reach ≤ S.reach
  fixed : ∀ s ∈ R.fixed, s ∈ S.fixed
  named : ∀ b ∈ R.named, b ∈ S.named

theorem Risk.Le.refl (R : Risk) : R.Le R := ⟨Nat.le_refl _,Nat.le_refl _,fun _ m => m,fun _ m => m⟩
theorem Risk.Le.trans {R S T : Risk} (a : R.Le S) (b : S.Le T) : R.Le T :=
  ⟨Nat.le_trans a.bits b.bits,Nat.le_trans a.reach b.reach,fun s m => b.fixed s (a.fixed s m),fun s m => b.named s (a.named s m)⟩
theorem Risk.le_left (R S : Risk) : R.Le (R.join S) :=
  ⟨Nat.le_max_left _ _,Nat.le_max_left _ _,fun _ m => List.mem_append_left _ m,fun _ m => List.mem_append_left _ m⟩
theorem Risk.le_right (R S : Risk) : S.Le (R.join S) :=
  ⟨Nat.le_max_right _ _,Nat.le_max_right _ _,fun _ m => List.mem_append_right _ m,fun _ m => List.mem_append_right _ m⟩

theorem Risk.Within.wider {R S : Risk} (le : R.Le S) {x : Nat} : R.Within x → S.Within x
  | ⟨s,m,h⟩ => ⟨s,le.fixed s m,h⟩

theorem Risk.Strikes.wider {R S : Risk} (le : R.Le S) {v : Nat} : R.Strikes v → S.Strikes v
  | ⟨i,lt,h⟩ => ⟨i,Nat.lt_of_lt_of_le lt le.reach,h.wider le⟩

theorem Risk.Meet.wider {R S : Risk} (le : R.Le S) {v w : Nat} : R.Meet v w → S.Meet v w
  | .inl same => .inl (by
      unfold root at same ⊢
      rw [← Nat.add_sub_cancel' le.bits,Nat.shiftRight_add,Nat.shiftRight_add,same])
  | .inr ⟨i,hi,j,hj,same⟩ => .inr ⟨i,Nat.lt_of_lt_of_le hi le.reach,j,Nat.lt_of_lt_of_le hj le.reach,same⟩

theorem Leads.wider {H : Hash} {R S : Risk} (le : R.Le S) {a b : List Bytes} (sub : ∀ p ∈ a, p ∈ b) {p : Bytes}
    (h : Leads H R a p) : Leads H S b p := by
  induction h with
  | first m n w => exact .first (sub _ m) n (w.wider le)
  | behind m _ lt n ih => exact .behind (sub _ m) ih (Nat.lt_of_lt_of_le lt le.reach) n

theorem Leads.asked {H : Hash} {R : Risk} {a : List Bytes} {p : Bytes} : Leads H R a p → p ∈ a
  | .first m .. | .behind m .. => m

theorem Meets.wider {H : Hash} {R S : Risk} (le : R.Le S) {a b : List Bytes} (sub : ∀ p ∈ a, p ∈ b)
    (h : Meets H R a) : Meets H S b := by
  rcases h with ⟨p,hp,q,hq,ne,meet⟩ | ⟨p,leads,strikes⟩
  · exact .inl ⟨p,sub p hp,q,sub q hq,ne,meet.wider le⟩
  · exact .inr ⟨p,leads.wider le sub,strikes.wider le⟩

/-- More room and more questions only add collisions. -/
theorem Collides.wider {H : Hash} {R S : Risk} (le : R.Le S) {a b : List Bytes} (sub : ∀ p ∈ a, p ∈ b)
    (h : Collides H R a) : Collides H S b := by
  rcases h with meets | ⟨p,named,ne⟩
  · refine .inl (meets.wider le fun p m => ?_)
    rcases List.mem_append.mp m with m | m
    · exact List.mem_append_left _ (le.named p m)
    · exact List.mem_append_right _ (sub p m)
  · exact .inr ⟨p,le.named p named,ne⟩

theorem Collides.mono {H : Hash} {R : Risk} {a b : List Bytes} (sub : ∀ p ∈ a, p ∈ b) (h : Collides H R a) : Collides H R b :=
  h.wider (.refl R) sub

/-- Without collisions, the hash of a named input is its keccak. -/
theorem Collides.keccak {H : Hash} {R : Risk} {asked : List Bytes} (safe : ¬ Collides H R asked) {b : Bytes}
    (named : b ∈ R.named) : H.word b = EVM.keccak b :=
  Classical.byContradiction fun ne => safe (.inr ⟨b,named,ne⟩)

/-- Without collisions, every slot behind the hash of a way that begins in a fixed range lies below `2^256`, if slot 0 is in a
    fixed range: otherwise the record would wrap around to slot 0. Solidity's loops over the words of a long string count up
    from the hash and stop at its end, so this is what a path needs to leave them. -/
theorem Collides.low {H : Hash} {R : Risk} {asked : List Bytes} (safe : ¬ Collides H R asked) {p : Bytes} {x : Nat}
    (m : p ∈ asked) (names : Names p x) (within : R.Within x) (zero : R.Within 0) {k : Nat} (lt : k < R.reach) :
    H.word p + k < modulus := by
  refine Nat.lt_of_not_le fun le => safe (.inl (.inr ⟨p,.first (List.mem_append_right _ m) names within,?_⟩))
  have := H.lt p
  refine ⟨modulus - H.word p,by omega,?_⟩
  rw [show H.word p + (modulus - H.word p) = modulus by omega,Nat.mod_self]
  exact zero

/-- The same for the hash of a fixed slot itself, as Solidity takes it for the words of a long string or the elements of
    a list. -/
theorem Collides.low_slot {H : Hash} {R : Risk} {asked : List Bytes} (safe : ¬ Collides H R asked) {x : Nat}
    (m : write 32 x ∈ asked) (within : R.Within x) (zero : R.Within 0) {k : Nat} (lt : k < R.reach) :
    H.word (write 32 x) + k < modulus :=
  Collides.low safe m ⟨[],.inl (List.nil_append _).symm⟩ within zero lt

/-- The named inputs are apart under keccak: no two of their records meet, and none reaches a fixed range. A family checks
    this by computation, see `Risk.clean`. -/
def Risk.Clean (R : Risk) : Prop :=
  (∀ p ∈ R.named, ∀ q ∈ R.named, p ≠ q → ¬ R.Meet (EVM.keccak p) (EVM.keccak q)) ∧
    ∀ p ∈ R.named, ¬ R.Strikes (EVM.keccak p)

/-- Records behind `v` and `w` may meet: their roots agree, or they lie less than `reach` apart around the circle. -/
def Risk.near (R : Risk) (v w : Nat) : Bool :=
  root R.fieldBits v == root R.fieldBits w || decide ((w + modulus - v) % modulus < R.reach) ||
    decide ((v + modulus - w) % modulus < R.reach)

/-- A record behind `v` may reach a fixed range: it begins in one, or one begins less than `reach` behind it. -/
def Risk.hits (R : Risk) (v : Nat) : Bool :=
  R.fixed.any fun s => decide (s.1 ≤ v ∧ v < s.1 + s.2) || decide ((s.1 + modulus - v) % modulus < R.reach)

/-- Computed: the named inputs are apart under keccak. Two members of a family may name the same input. -/
def Risk.clean (R : Risk) : Bool :=
  let hs := R.named.map fun p => (p,EVM.keccak p)
  hs.all fun a => !R.hits a.2 && hs.all fun b => decide (a.1 = b.1) || !R.near a.2 b.2

theorem Risk.near_of_meet {R : Risk} {v w : Nat} (hv : v < modulus) (hw : w < modulus) (h : R.Meet v w) :
    R.near v w = true := by
  unfold Risk.near
  rcases h with same | ⟨i,hi,j,hj,e⟩
  · simp [same]
  · have : (w + modulus - v) % modulus < R.reach ∨ (v + modulus - w) % modulus < R.reach := by
      unfold modulus at *
      omega
    rcases this with h | h <;> simp [h]

theorem Risk.hits_of_strikes {R : Risk} {v : Nat} (hv : v < modulus) (h : R.Strikes v) : R.hits v = true := by
  obtain ⟨i,hi,s,m,lo,up⟩ := h
  refine List.any_eq_true.mpr ⟨s,m,?_⟩
  have : (s.1 ≤ v ∧ v < s.1 + s.2) ∨ (s.1 + modulus - v) % modulus < R.reach := by
    unfold modulus at *
    omega
  rcases this with h | h <;> simp [h]

theorem Risk.clean_sound {R : Risk} (h : R.clean = true) : R.Clean := by
  simp only [Risk.clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_map,Bool.not_eq_true',
    Bool.or_eq_true] at h
  have each := h
  refine ⟨fun p mp q mq ne meet => ?_,fun p mp strikes => ?_⟩
  · have := ((each (p,_) ⟨p,mp,rfl⟩).2 (q,_) ⟨q,mq,rfl⟩).resolve_left ne
    rw [Risk.near_of_meet (EVM.keccak_lt p) (EVM.keccak_lt q) meet] at this
    contradiction
  · have := (each (p,_) ⟨p,mp,rfl⟩).1
    rw [Risk.hits_of_strikes (EVM.keccak_lt p) strikes] at this
    contradiction

/-- With the real keccak, nothing collides before anything is hashed, if the named inputs are apart. -/
theorem Collides.none {R : Risk} (clean : R.Clean) : ¬ Collides Hash.keccak R [] := by
  rintro ((⟨p,mp,q,mq,ne,meet⟩ | ⟨p,leads,strikes⟩) | ⟨b,_,ne⟩)
  · rw [List.append_nil] at mp mq
    exact clean.1 p mp q mq ne meet
  · have := leads.asked
    rw [List.append_nil] at this
    exact clean.2 p this strikes
  · exact ne rfl

/-- Nothing collides before anything is hashed, for any hash, if nothing is named. -/
theorem Collides.none_plain {H : Hash} {R : Risk} (plain : R.named = []) : ¬ Collides H R [] := by
  rintro ((⟨_,m,_⟩ | ⟨_,leads,_⟩) | ⟨_,m,_⟩)
  · rw [plain] at m; cases m
  · have := leads.asked
    rw [plain] at this; cases this
  · rw [plain] at m; cases m

/-! ### A way with its hashes -/

/-- What is hashed at a link: Solidity hashes the key before the slot, Vyper the slot before the key. -/
def joined (slotFirst : Bool) (here : Nat) (key : Bytes) : Bytes :=
  if slotFirst then write 32 here ++ key else key ++ write 32 here

/-- The slot at the end of a way. -/
def arrive [H : Hash] (slotFirst : Bool) : Nat → List (Bytes × Nat) → Nat
  | here, [] => here
  | here, (key,far)::ls => arrive slotFirst ((H.word (joined slotFirst here key) + far) % modulus) ls

/-- Everything that is hashed on a way. -/
def hashes [H : Hash] (slotFirst : Bool) : Nat → List (Bytes × Nat) → List Bytes
  | _, [] => []
  | here, (key,far)::ls =>
    joined slotFirst here key :: hashes slotFirst ((H.word (joined slotFirst here key) + far) % modulus) ls

section
variable [H : Hash] {f : Bool} {R : Risk} {asked : List Bytes}

omit H in
theorem joined_names (f : Bool) (x : Nat) (key : Bytes) : Names (joined f x key) x := by
  unfold joined
  split
  · exact ⟨key,.inr rfl⟩
  · exact ⟨key,.inl rfl⟩

omit H in
theorem joined_inj {x y : Nat} {k l : Bytes} (hx : x < modulus) (hy : y < modulus) (h : joined f x k = joined f y l) :
    x = y ∧ k = l := by
  unfold joined at h
  split at h
  · have ⟨a,b⟩ := List.append_inj h (by simp)
    exact ⟨write_inj (n := 32) hx hy a,b⟩
  · have ⟨a,b⟩ := List.append_inj' h (by simp)
    exact ⟨write_inj (n := 32) hx hy b,a⟩

theorem arrive_snoc (n : Nat) (ls : List (Bytes × Nat)) (x : Bytes × Nat) :
    arrive f n (ls ++ [x]) = (H.word (joined f (arrive f n ls) x.1) + x.2) % modulus := by
  induction ls generalizing n with
  | nil => rfl
  | cons y ls ih => exact ih _

theorem hashes_snoc (n : Nat) (ls : List (Bytes × Nat)) (x : Bytes × Nat) :
    hashes f n (ls ++ [x]) = hashes f n ls ++ [joined f (arrive f n ls) x.1] := by
  induction ls generalizing n with
  | nil => rfl
  | cons y ls ih => exact congrArg (_ :: ·) (ih _)

theorem arrive_lt {n : Nat} (hn : n < modulus) (ls : List (Bytes × Nat)) : arrive f n ls < modulus := by
  induction ls generalizing n with
  | nil => exact hn
  | cons x ls ih => exact ih (Nat.mod_lt _ (by decide))

/-- A way that begins in a fixed range hashes only what leads from there. -/
theorem hashes_lead {ls : List (Bytes × Nat)} : ∀ {n : Nat}, (R.Within n ∨ ∃ q i, Leads H R asked q ∧ i < R.reach ∧ n = (H.word q + i) % modulus) →
    (∀ x ∈ ls, x.2 < R.reach) → (∀ p ∈ hashes f n ls, p ∈ asked) → ∀ p ∈ hashes f n ls, Leads H R asked p := by
  induction ls with
  | nil => intro _ _ _ _ p m; cases m
  | cons x ls ih =>
    intro n start small all p m
    have here : Leads H R asked (joined f n x.1) := by
      have known := all _ List.mem_cons_self
      rcases start with w | ⟨q,i,leads,lt,rfl⟩
      · exact .first known (joined_names f n x.1) w
      · exact .behind known leads lt (joined_names f _ x.1)
    rcases List.mem_cons.mp m with rfl | m
    · exact here
    · exact ih (.inr ⟨_,_,here,small x List.mem_cons_self,rfl⟩) (fun y my => small y (List.mem_cons_of_mem _ my))
        (fun q mq => all q (List.mem_cons_of_mem _ mq)) p m

/-- Two ways to one slot are the same way, if nothing collides. -/
theorem arrive_inj (safe : ¬ Meets H R asked) (big : R.reach ≤ modulus) {n m : Nat} (hn : R.Within n) (hm : R.Within m)
    (ln : n < modulus) (lm : m < modulus) (k : Nat) : ∀ {ls ms : List (Bytes × Nat)}, ls.length ≤ k →
    (∀ x ∈ ls, x.2 < R.reach) → (∀ x ∈ ms, x.2 < R.reach) →
    (∀ p ∈ hashes f n ls, p ∈ asked) → (∀ p ∈ hashes f m ms, p ∈ asked) →
    arrive f n ls = arrive f m ms → n = m ∧ ls = ms := by
  -- the end of a way with a hash is not in a fixed range
  have strike {n a : Nat} {ls : List (Bytes × Nat)} {x : Bytes × Nat} (hn : R.Within n) (ha : R.Within a)
      (small : ∀ y ∈ ls ++ [x], y.2 < R.reach) (known : ∀ p ∈ hashes f n (ls ++ [x]), p ∈ asked)
      (e : arrive f n (ls ++ [x]) = a) : False := by
    refine safe (.inr ⟨joined f (arrive f n ls) x.1,hashes_lead (.inl hn) small known _ ?_,
      x.2,small x (List.mem_append_right _ List.mem_cons_self),?_⟩)
    · rw [hashes_snoc]; exact List.mem_append_right _ List.mem_cons_self
    · rw [← arrive_snoc,e]; exact ha
  induction k with
  | zero =>
    intro ls ms len small small' known known' e
    cases List.eq_nil_of_length_eq_zero (Nat.le_zero.mp len)
    rcases List.eq_nil_or_concat ms with rfl | ⟨ms,y,rfl⟩
    · exact ⟨e,rfl⟩
    · rw [List.concat_eq_append] at small' known' e
      exact (strike hm hn small' known' e.symm).elim
  | succ k ih =>
    intro ls ms len small small' known known' e
    rcases List.eq_nil_or_concat ls with rfl | ⟨ls,x,rfl⟩ <;> rcases List.eq_nil_or_concat ms with rfl | ⟨ms,y,rfl⟩
    · exact ⟨e,rfl⟩
    · rw [List.concat_eq_append] at small' known' e
      exact (strike hm hn small' known' e.symm).elim
    · rw [List.concat_eq_append] at small known e
      exact (strike hn hm small known e).elim
    · rw [List.concat_eq_append] at small known len e ⊢
      rw [List.concat_eq_append] at small' known' e ⊢
      have lx := small x (List.mem_append_right _ List.mem_cons_self)
      have ly := small' y (List.mem_append_right _ List.mem_cons_self)
      rw [hashes_snoc] at known known'
      rw [arrive_snoc,arrive_snoc] at e
      by_cases same : joined f (arrive f n ls) x.1 = joined f (arrive f m ms) y.1
      · have ⟨slots,keys⟩ := joined_inj (arrive_lt ln ls) (arrive_lt lm ms) same
        rw [same] at e
        have offs : x.2 = y.2 := by
          generalize H.word (joined f (arrive f m ms) y.1) = h at e
          have := Nat.lt_of_lt_of_le lx big
          have := Nat.lt_of_lt_of_le ly big
          unfold modulus at *
          omega
        rw [List.length_append,List.length_cons,List.length_nil] at len
        have ⟨first,rest⟩ := ih (ls := ls) (ms := ms) (by omega) (fun z mz => small z (List.mem_append_left _ mz))
          (fun z mz => small' z (List.mem_append_left _ mz)) (fun p mp => known p (List.mem_append_left _ mp))
          (fun p mp => known' p (List.mem_append_left _ mp)) slots
        exact ⟨first,by rw [rest,show x = y from Prod.ext keys offs]⟩
      · exact (safe (.inl ⟨_,known _ (List.mem_append_right _ List.mem_cons_self),
          _,known' _ (List.mem_append_right _ List.mem_cons_self),same,.inr ⟨_,lx,_,ly,e⟩⟩)).elim
end

end Hence.Core.Storage
