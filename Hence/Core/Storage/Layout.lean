import Hence.EVM.Storage

/-! The storage scheme of every Core package.

Scalars and direct banks live where bit 161 is clear. A hashed cell lives at
`(2^161 ||| H(tag, k1, …, kn)) ^^^ field`. The forced bit separates the two
regions for every `H`. A field is combined by XOR, so no carry can leave the
region and the fields of one record are always distinct. -/
namespace Hence.Core.Storage
open EVM (Bytes Hash modulus write)

/-- One storage family. `scalar` lists a slot per field. `direct` lists a bank
    per field and adds one key below `2^bits`. `hashed` lists the byte width
    of each key in the preimage. -/
inductive Entry where
  | scalar (slots : List Nat)
  | direct (banks : List Nat) (bits : Nat)
  | hashed (tag : Nat) (widths : List Nat) (fields : Nat)
  deriving DecidableEq, Repr

/-- All hashed families use `tagBytes` bytes for the tag and have at most
    `2^fieldBits` fields. -/
structure Layout where
  entries : List Entry
  tagBytes : Nat := 32
  fieldBits : Nat := 0
  deriving DecidableEq, Repr

/-- A logical storage word: a family by its index, its keys and a field. -/
structure Cell where
  entry : Nat
  keys : List Nat := []
  field : Nat := 0
  deriving DecidableEq, Repr

/-- The occupied intervals below the hashed region, one per field. -/
def Entry.spans : Entry → List (Nat × Nat)
  | .scalar slots => slots.map (·, 1)
  | .direct banks bits => banks.map (·, 2^bits)
  | .hashed .. => []

def Entry.tag? : Entry → Option Nat
  | .hashed tag .. => some tag
  | _ => none

/-- Bit 161 is clear on the whole interval. -/
def low (s : Nat × Nat) : Bool := s.1 % 2^162 + s.2 ≤ 2^161 && s.1 + s.2 ≤ modulus

def apart (a b : Nat × Nat) : Bool := a.1 + a.2 ≤ b.1 || b.1 + b.2 ≤ a.1

def Entry.bounded (tagBytes fieldBits : Nat) : Entry → Bool
  | .hashed tag _ fields => tag < 256^tagBytes && fields ≤ 2^fieldBits
  | _ => true

/-- The compiler of a package chooses the layout, and `fieldBits` weakens the assumption about the hash: `Collides` ignores
    so many bits. The records of a contract have few fields, so 32 are enough. With 161 bits an attacker could find a
    collision, and then the theorem would say nothing. -/
def Layout.check (L : Layout) : Bool :=
  let spans := L.entries.flatMap Entry.spans
  L.fieldBits ≤ 5 && spans.all low && decide (spans.Pairwise (apart · ·)) &&
    decide (L.entries.filterMap Entry.tag?).Nodup &&
    L.entries.all (Entry.bounded L.tagBytes L.fieldBits)

/-- The only obligation on a layout. Discharge it with `by decide`. -/
def Layout.WellFormed (L : Layout) : Prop := L.check = true

instance (L : Layout) : Decidable L.WellFormed := inferInstanceAs (Decidable (_ = _))

def Fits : List Nat → List Nat → Prop
  | [], [] => True
  | k::ks, w::ws => k < 256^w ∧ Fits ks ws
  | _, _ => False

def Entry.Admits : Entry → List Nat → Nat → Prop
  | .scalar slots, ks, i => ks = [] ∧ i < slots.length
  | .direct banks bits, ks, i => (∃ k, ks = [k] ∧ k < 2^bits) ∧ i < banks.length
  | .hashed _ widths fields, ks, i => Fits ks widths ∧ i < fields

/-- Keys of the right number and width, and an existing field. -/
def Layout.Valid (L : Layout) (c : Cell) : Prop :=
  ∃ e, L.entries[c.entry]? = some e ∧ e.Admits c.keys c.field

def encode : List Nat → List Nat → Bytes
  | k::ks, w::ws => write w k ++ encode ks ws
  | _, _ => []

/-- The bytes hashed for a cell. Direct cells hash nothing. -/
def Layout.preimage (L : Layout) (c : Cell) : Option Bytes :=
  match L.entries[c.entry]? with
  | some (.hashed tag widths _) => some (write L.tagBytes tag ++ encode c.keys widths)
  | _ => none

def hashedSlot (h field : Nat) : Nat := (2^161 ||| h) ^^^ field

def Layout.slot [H : Hash] (L : Layout) (c : Cell) : Nat :=
  match L.entries[c.entry]? with
  | some (.scalar slots) => slots[c.field]?.getD 0
  | some (.direct banks _) => banks[c.field]?.getD 0 + c.keys.headD 0
  | some (.hashed tag widths _) =>
    hashedSlot (H.word (write L.tagBytes tag ++ encode c.keys widths)) c.field
  | none => 0

/-- What two records share exactly when some of their fields share a slot. -/
def root (fieldBits h : Nat) : Nat := (2^161 ||| h) >>> fieldBits

/-- Two different queried preimages whose records overlap at some offsets. -/
def Collides (H : Hash) (fieldBits : Nat) (asked : List Bytes) : Prop :=
  ∃ p ∈ asked, ∃ q ∈ asked, p ≠ q ∧ root fieldBits (H.word p) = root fieldBits (H.word q)

/-- The hash of this cell, if any, has been queried. -/
def Layout.Asked (L : Layout) (asked : List Bytes) (c : Cell) : Prop :=
  ∀ p, L.preimage c = some p → p ∈ asked

/-- No cell of the layout has this slot. A cell counts if its preimage was hashed in this history. -/
def Layout.Outside [Hash] (L : Layout) (asked : List Bytes) (x : Nat) : Prop :=
  ∀ c, L.Valid c → L.Asked asked c → L.slot c ≠ x

theorem Collides.mono {H : Hash} {n : Nat} {a b : List Bytes} (sub : ∀ p ∈ a, p ∈ b)
    (h : Collides H n a) : Collides H n b := by
  obtain ⟨p,hp,q,hq,rest⟩ := h
  exact ⟨p,sub p hp,q,sub q hq,rest⟩

theorem Layout.Asked.mono {L : Layout} {a b : List Bytes} {c : Cell} (sub : ∀ p ∈ a, p ∈ b)
    (h : L.Asked a c) : L.Asked b c := fun p hp => sub p (h p hp)

theorem write_inj {n a b : Nat} (ha : a < 256^n) (hb : b < 256^n)
    (h : write n a = write n b) : a = b := by
  have := congrArg (EVM.read n) h
  rwa [EVM.read_write,EVM.read_write,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at this

theorem encode_inj {ws ks js : List Nat} (hk : Fits ks ws) (hj : Fits js ws)
    (h : encode ks ws = encode js ws) : ks = js := by
  induction ws generalizing ks js with
  | nil => cases ks <;> cases js <;> simp_all [Fits]
  | cons w ws ih =>
    cases ks <;> cases js <;> simp only [Fits] at hk hj
    rename_i k ks j js
    obtain ⟨first,rest⟩ := List.append_inj h (by simp)
    rw [write_inj hk.1 hj.1 first,ih hk.2 hj.2 rest]

variable {L : Layout}

structure Layout.Facts (L : Layout) : Prop where
  bits : L.fieldBits ≤ 161
  low : ∀ s ∈ L.entries.flatMap Entry.spans, low s = true
  spans : (L.entries.flatMap Entry.spans).Pairwise (apart · ·)
  tags : (L.entries.filterMap Entry.tag?).Nodup
  bounded : ∀ e ∈ L.entries, e.bounded L.tagBytes L.fieldBits = true

theorem Layout.WellFormed.facts (h : L.WellFormed) : L.Facts := by
  unfold WellFormed check at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨Nat.le_trans h.1.1.1.1 (by decide),h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

private theorem pairwise_index {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    {i j : Nat} {a b : α} (ha : l[i]? = some a) (hb : l[j]? = some b) (ne : i ≠ j) :
    R a b ∨ R b a := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact .inl (h i j hi hj lt)
  · exact .inr (h j i hj hi lt)

private theorem same_tag (f : L.Facts) {i j tag : Nat} {ws us : List Nat} {n m : Nat}
    (hi : L.entries[i]? = some (.hashed tag ws n)) (hj : L.entries[j]? = some (.hashed tag us m)) :
    i = j := by
  apply Classical.byContradiction
  intro ne
  have tags := f.tags
  rw [List.Nodup,List.pairwise_filterMap] at tags
  rcases pairwise_index tags hi hj ne with h | h <;> exact h tag rfl tag rfl rfl

/-- Different hashed records have different preimages. -/
theorem Layout.preimage_inj (wf : L.WellFormed) {c d : Cell} {p : Bytes}
    (vc : L.Valid c) (vd : L.Valid d) (hc : L.preimage c = some p) (hd : L.preimage d = some p) :
    c.entry = d.entry ∧ c.keys = d.keys := by
  have f := wf.facts
  obtain ⟨e,he,ae⟩ := vc
  obtain ⟨g,hg,ag⟩ := vd
  unfold Layout.preimage at hc hd
  rw [he] at hc; rw [hg] at hd
  cases e <;> simp only [reduceCtorEq] at hc
  cases g <;> simp only [reduceCtorEq] at hd
  rename_i t ws n u us m
  have eq := (Option.some.inj hc).trans (Option.some.inj hd).symm
  obtain ⟨tagEq,rest⟩ := List.append_inj eq (by simp)
  have bt := f.bounded _ (List.mem_of_getElem? he)
  have bu := f.bounded _ (List.mem_of_getElem? hg)
  simp only [Entry.bounded,Bool.and_eq_true,decide_eq_true_eq] at bt bu
  have tag := write_inj bt.1 bu.1 tagEq
  subst tag
  have idx := same_tag f he hg
  rw [idx,hg] at he
  cases he
  exact ⟨idx,encode_inj ae.1 ag.1 rest⟩

private theorem xor_cancel {a b c : Nat} (h : a ^^^ b = a ^^^ c) : b = c := by
  have := congrArg (a ^^^ ·) h
  simpa only [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using this

theorem root_hashedSlot {n h i : Nat} (hi : i < 2^n) : hashedSlot h i >>> n = root n h := by
  rw [hashedSlot,Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow i,Nat.div_eq_of_lt hi,
    Nat.xor_zero,root]

theorem hashedSlot_bit {n h i : Nat} (hn : n ≤ 161) (hi : i < 2^n) :
    (hashedSlot h i).testBit 161 = true := by
  have : i.testBit 161 = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hn))
  rw [hashedSlot,Nat.testBit_xor,Nat.testBit_or,this,Nat.testBit_two_pow_self]; rfl

/-- The regions are disjoint for every hash value, with no assumption. -/
theorem hashedSlot_ne {n x h i : Nat} (hx : x.testBit 161 = false) (hn : n ≤ 161) (hi : i < 2^n) :
    x ≠ hashedSlot h i := by
  intro eq
  rw [eq,hashedSlot_bit hn hi] at hx
  contradiction

theorem hashedSlot_lt {n h i : Nat} (hh : h < modulus) (hn : n ≤ 161) (hi : i < 2^n) :
    hashedSlot h i < modulus :=
  Nat.xor_lt_two_pow (Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (by decide)) hh)
    (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))

theorem low_bit {x : Nat} (h : x % 2^162 < 2^161) : x.testBit 161 = false := by
  have := Nat.testBit_mod_two_pow x 162 161
  rw [Nat.testBit_lt_two_pow h] at this
  simpa using this.symm

section
variable [H : Hash]

private structure Placed (L : Layout) (c : Cell) (e : Entry) (s : Nat × Nat) (off : Nat) : Prop where
  span : e.spans[c.field]? = some s
  slot : L.slot c = s.1 + off
  below : off < s.2
  keys : ∀ {d : Cell}, L.entries[d.entry]? = some e →
    d.entry = c.entry → d.field = c.field → e.Admits d.keys d.field →
    L.slot d = L.slot c → d.keys = c.keys

private theorem placed {c : Cell} {e : Entry} (he : L.entries[c.entry]? = some e)
    (adm : e.Admits c.keys c.field) (dir : e.tag? = none) : ∃ s off, Placed L c e s off := by
  cases e with
  | hashed => contradiction
  | scalar slots =>
    obtain ⟨ks,hi⟩ := adm
    refine ⟨(slots[c.field],1),0,by simp [Entry.spans,hi],by simp [Layout.slot,he,hi],Nat.one_pos,?_⟩
    intro d _ _ _ ad _
    rw [ks,ad.1]
  | direct banks bits =>
    obtain ⟨⟨k,ks,hk⟩,hi⟩ := adm
    refine ⟨(banks[c.field],2^bits),k,by simp [Entry.spans,hi],by simp [Layout.slot,he,hi,ks],hk,?_⟩
    intro d hd _ same ad eq
    obtain ⟨⟨j,js,_⟩,_⟩ := ad
    simp only [Layout.slot,he,hd,same,ks,js,List.headD_cons] at eq
    rw [ks,js,Nat.add_left_cancel eq]

private theorem Placed.low {c : Cell} {e : Entry} {s : Nat × Nat} {off : Nat}
    (p : Placed L c e s off) (f : L.Facts) (he : L.entries[c.entry]? = some e) :
    (L.slot c).testBit 161 = false ∧ L.slot c < modulus := by
  have := f.low s (List.mem_flatMap.mpr ⟨e,List.mem_of_getElem? he,List.mem_of_getElem? p.span⟩)
  simp only [Storage.low,Bool.and_eq_true,decide_eq_true_eq] at this
  have below := p.below
  rw [p.slot]
  exact ⟨low_bit (by omega),by omega⟩

private theorem hashed_slot {c : Cell} {tag : Nat} {ws : List Nat} {n : Nat}
    (he : L.entries[c.entry]? = some (.hashed tag ws n)) :
    ∃ p, L.preimage c = some p ∧ L.slot c = hashedSlot (H.word p) c.field :=
  ⟨write L.tagBytes tag ++ encode c.keys ws,by simp only [Layout.preimage,he],by simp only [Layout.slot,he]⟩

omit H in
private theorem field_lt (f : L.Facts) {c : Cell} {tag : Nat} {ws : List Nat} {n : Nat}
    (he : L.entries[c.entry]? = some (.hashed tag ws n))
    (adm : (Entry.hashed tag ws n).Admits c.keys c.field) : c.field < 2^L.fieldBits := by
  have := f.bounded _ (List.mem_of_getElem? he)
  simp only [Entry.bounded,Bool.and_eq_true,decide_eq_true_eq] at this
  exact Nat.lt_of_lt_of_le adm.2 this.2

theorem Layout.slot_lt (wf : L.WellFormed) {c : Cell} (v : L.Valid c) : L.slot c < modulus := by
  have f := wf.facts
  obtain ⟨e,he,adm⟩ := v
  cases tag : e.tag? with
  | none => obtain ⟨_,_,p⟩ := placed he adm tag; exact (p.low f he).2
  | some =>
    cases e <;> try contradiction
    obtain ⟨p,_,eq⟩ := hashed_slot he
    rw [eq]
    exact hashedSlot_lt (H.lt p) f.bits (field_lt f he adm)

/-- For every hash: cells whose preimages do not collide never alias. -/
theorem Layout.slot_inj (wf : L.WellFormed) {asked : List Bytes}
    (safe : ¬ Collides H L.fieldBits asked) {c d : Cell} (vc : L.Valid c) (vd : L.Valid d)
    (ac : L.Asked asked c) (ad : L.Asked asked d) (eq : L.slot c = L.slot d) : c = d := by
  have f := wf.facts
  have ⟨e,he,ae⟩ := vc
  have ⟨g,hg,ag⟩ := vd
  cases te : e.tag? with
  | none =>
    obtain ⟨s,off,p⟩ := placed he ae te
    cases tg : g.tag? with
    | some =>
      cases g <;> try contradiction
      obtain ⟨q,_,sl⟩ := hashed_slot hg
      have clear := (p.low f he).1
      rw [eq,sl,hashedSlot_bit f.bits (field_lt f hg ag)] at clear
      contradiction
    | none =>
      obtain ⟨t,off',q⟩ := placed hg ag tg
      have disjoint : ∀ {a b : Nat × Nat}, apart a b = true → a = s ∧ b = t ∨ a = t ∧ b = s → False := by
        intro a b h which
        simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at h
        have := p.slot; have := q.slot; have := p.below; have := q.below
        rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
      obtain ⟨inside,across⟩ := List.pairwise_flatMap.mp f.spans
      by_cases idx : c.entry = d.entry
      · rw [idx,hg] at he
        cases he
        by_cases fld : c.field = d.field
        · have := q.keys (idx ▸ hg) idx fld ae eq
          cases c; cases d; simp_all
        · exact ((pairwise_index (inside _ (List.mem_of_getElem? hg)) p.span q.span fld).elim
            (disjoint · (.inl ⟨rfl,rfl⟩)) (disjoint · (.inr ⟨rfl,rfl⟩))).elim
      · have ms := List.mem_of_getElem? p.span
        have mt := List.mem_of_getElem? q.span
        exact ((pairwise_index across he hg idx).elim
          (fun h => disjoint (h _ ms _ mt) (.inl ⟨rfl,rfl⟩))
          (fun h => disjoint (h _ mt _ ms) (.inr ⟨rfl,rfl⟩))).elim
  | some =>
    cases e <;> try contradiction
    obtain ⟨p,hp,sl⟩ := hashed_slot he
    have fc := field_lt f he ae
    cases tg : g.tag? with
    | none =>
      obtain ⟨_,_,q⟩ := placed hg ag tg
      have clear := (q.low f hg).1
      rw [←eq,sl,hashedSlot_bit f.bits fc] at clear
      contradiction
    | some =>
      cases g <;> try contradiction
      obtain ⟨q,hq,sr⟩ := hashed_slot hg
      rw [sl,sr] at eq
      have roots := congrArg (· >>> L.fieldBits) eq
      simp only [root_hashedSlot fc,root_hashedSlot (field_lt f hg ag)] at roots
      by_cases same : p = q
      · subst same
        have ⟨hi,hk⟩ := Layout.preimage_inj wf vc vd hp hq
        have fld : c.field = d.field := xor_cancel eq
        cases c; cases d; simp_all
      · exact (safe ⟨p,ac p hp,q,ad q hq,same,roots⟩).elim

/-- Records with one preimage, or none, need no assumption about the hash. -/
theorem Layout.slot_inj_same (wf : L.WellFormed) {c d : Cell} (vc : L.Valid c) (vd : L.Valid d)
    (same : L.preimage c = L.preimage d) (eq : L.slot c = L.slot d) : c = d := by
  refine Layout.slot_inj wf (asked := (L.preimage c).toList) ?_ vc vd
    (fun p hp => by simp [hp]) (fun p hp => by simp [same,hp]) eq
  rintro ⟨p,hp,q,hq,ne,_⟩
  simp only [Option.mem_toList] at hp hq
  exact ne (Option.some.inj (hp.symm.trans hq))

/-- A direct cell aliases no other cell, for every hash and with no assumption
    about collisions. -/
theorem Layout.slot_inj_direct (wf : L.WellFormed) {c d : Cell} (vc : L.Valid c) (vd : L.Valid d)
    (direct : L.preimage c = none) (eq : L.slot c = L.slot d) : c = d := by
  refine Layout.slot_inj wf (asked := (L.preimage d).toList) ?_ vc vd
    (fun p hp => by rw [direct] at hp; contradiction) (fun p hp => by simp [hp]) eq
  rintro ⟨p,hp,q,hq,ne,_⟩
  simp only [Option.mem_toList] at hp hq
  exact ne (Option.some.inj (hp.symm.trans hq))

theorem Layout.slot_eq_iff (wf : L.WellFormed) {asked : List Bytes}
    (safe : ¬ Collides H L.fieldBits asked) {c d : Cell} (vc : L.Valid c) (vd : L.Valid d)
    (ac : L.Asked asked c) (ad : L.Asked asked d) : L.slot c = L.slot d ↔ c = d :=
  ⟨Layout.slot_inj wf safe vc vd ac ad,fun h => h ▸ rfl⟩

end
end Hence.Core.Storage
