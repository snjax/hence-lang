import Hence.Core.Storage.Risk

/-! Where the storage of a contract is.

There are two schemes. In ours, scalars, direct banks and rectangular tables live where bit 161 is clear. A hashed cell lives at
`(2^161 ||| H(tag, k1, …, kn)) ^^^ field`. The forced bit separates the two regions for every `H`. A field is combined by
XOR, so no carry can leave the region and the fields of one record are always distinct.

In that of Solidity and Vyper a cell is at the end of a way from a literal slot, see `Hence.Core.Storage.Chain`. Nothing is
forced there: that a hash is far from the numbers and from other records is an assumption about the hash. `Layout.risk` says
for both schemes what is assumed, and the theorem about collisions is the same. -/
namespace Hence.Core.Storage
open EVM (Bytes Hash modulus write)

/-- One storage family. `scalar` lists a slot per field. `direct` lists a bank
    per field and adds one key below `2^bits`. `hashed` lists the byte width
    of each key in the preimage. `chain` is a way in the scheme of Solidity and Vyper: a row from a literal slot, and
    then one hash after the other, each with a row behind it. A field of a record has a way of its own. -/
inductive Entry where
  | scalar (slots : List Nat)
  | direct (banks : List Nat) (bits : Nat)
  | hashed (tag : Nat) (widths : List Nat) (fields : Nat)
  | chain (first : Row) (rest : List Link)
  deriving DecidableEq, Repr

/-- How a contract makes a slot from a text: the hash of the text, the slot before it (ERC-1967), or the hash of that slot
    without its last byte (ERC-7201). -/
inductive Naming where
  | text
  | erc1967
  | erc7201
  deriving DecidableEq, Repr

/-- A slot with a name. Nobody can choose where it lies, for it is computed here from the text with the real hash. -/
structure Name where
  text : String
  how : Naming := .text
  deriving DecidableEq, Repr

def Name.bytes (n : Name) : Bytes := n.text.toUTF8.toList

def Name.slot (n : Name) : Nat :=
  let h := EVM.keccak n.bytes
  let before := (h + modulus - 1) % modulus
  match n.how with
  | .text => h
  | .erc1967 => before
  | .erc7201 => EVM.keccak (write 32 before) / 256 * 256

/-- Longer texts that contracts used before ERC-1967, fixed here and not by a package, so that nobody can choose them: the
    slot of the implementation in proxies of ZeppelinOS, which USDC has. -/
def Name.historic : List String := ["org.zeppelinos.proxy.implementation"]

/-- A text that is never hashed on a way. Everything that a way hashes holds a slot of 32 bytes, so a printable text of fewer
    bytes is none of it, and its slot does not lie where a way leads. A longer text could be a key and a slot together, with a
    slot that the author has found by trying keys and an index. ERC-7201 hashes the word just before the hash of its text,
    and no way leads there unless two hashes nearly meet, so its text may be longer. -/
def Name.honest (n : Name) : Bool :=
  !n.bytes.isEmpty && n.bytes.all (fun b => 0x20 ≤ b && b ≤ 0x7e) &&
    (n.how == .erc7201 || n.bytes.length < 32 || n.how == .text && Name.historic.contains n.text)

/-- All hashed families use `tagBytes` bytes for the tag and have at most
    `2^fieldBits` fields. Vyper hashes the slot before the key, `slotFirst`, and Solidity the key before the slot.
    `names` says which large slots are computed from a text. -/
structure Layout where
  entries : List Entry
  tagBytes : Nat := 32
  fieldBits : Nat := 0
  slotFirst : Bool := false
  names : List Name := []
  /-- Inputs whose keccak the code holds as constants. See `Risk.named`. -/
  named : List Bytes := []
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
  | .chain first _ => [(first.start, span first.dims)]

def Entry.tag? : Entry → Option Nat
  | .hashed tag .. => some tag
  | _ => none

/-- Bit 161 is clear on the whole interval. -/
def low (s : Nat × Nat) : Bool := s.1 % 2^162 + s.2 ≤ 2^161 && s.1 + s.2 ≤ modulus

def apart (a b : Nat × Nat) : Bool := a.1 + a.2 ≤ b.1 || b.1 + b.2 ≤ a.1

def Entry.bounded (tagBytes fieldBits : Nat) : Entry → Bool
  | .hashed tag _ fields => tag < 256^tagBytes && fields ≤ 2^fieldBits
  | .chain first rest => rest.isEmpty && fine first.dims
  | _ => true

/-- The ways to the cells of an entry, one per field. Scalars and banks have ways without a hash. -/
def Entry.ways : Entry → List (Row × List Link)
  | .scalar slots => slots.map fun s => (⟨s,[]⟩,[])
  | .direct banks bits => banks.map fun b => (⟨b,[⟨2^bits,1,0⟩]⟩,[])
  | .hashed .. => []
  | .chain first rest => [(first,rest)]

/-- The slots that a way takes before its first hash. A mapping begins in one of them. -/
def begins (w : Row × List Link) : Nat × Nat := (w.1.start,span w.1.dims)

def Entry.isChain : Entry → Bool
  | .chain .. => true
  | _ => false

/-- A row without hash links can also live in the direct region of the native layout.
    As soon as native hashes occur, every row must pass the native interval checks. -/
def Layout.chained (L : Layout) : Bool :=
  L.entries.any Entry.isChain && !L.entries.any (·.tag?.isSome)

/-- What has to be assumed about the hash. Without a hash behind which a record takes slots by addition, the fixed slots are
    never in danger. -/
def Layout.risk (L : Layout) : Risk :=
  let ways := L.entries.flatMap Entry.ways
  let far := reach (ways.flatMap (·.2))
  ⟨L.fieldBits,far,if far = 0 then [] else ways.map begins,L.named⟩

/-- These two ways never lead to one slot, or they lead there behind different hashes. -/
def waysApart (v w : Row × List Link) : Bool := v.1.apart w.1 || linksApart v.2 w.2

/-- Every fixed range lies among the small slots or begins shortly behind a slot with a name. The theorem says nothing about a
    history in which a hash meets a fixed range. If a package could choose any number for a fixed slot, it could take the
    hash of an entry that it knows, and bring such a history about. A record behind the hash of a key has at most `2^16`
    slots, and so has the range behind a name; only the elements of a list go further, from the hash of the list. Then
    whoever tries texts and keys together until a record reaches a named range needs more than `2^100` hashes. -/
def Layout.grounded (L : Layout) : Bool :=
  decide (L.names.map (·.text)).Nodup && L.names.all Name.honest &&
    (let slots := L.names.map Name.slot
    L.risk.fixed.all fun s => s.1 + s.2 ≤ 2^128 || slots.any fun n => n ≤ s.1 && s.1 + s.2 ≤ n + 2^16) &&
    (L.entries.flatMap Entry.ways).all fun w => w.2.all fun l => l.1.isNone || l.2.start + span l.2.dims ≤ 2^16

/-- The check for the scheme of Solidity and Vyper. A record behind a hash has at most `2^72` slots, and the fixed ranges
    have at most `2^128` together. So `Risk.cost` at `2^64` hashes is below `2^202`, a chance of `2^-54`. If the records and
    the fixed ranges are short, as without arrays, it is about `2^128`, as for our own layout. -/
def Layout.chains (L : Layout) : Bool :=
  let ways := L.entries.flatMap Entry.ways
  L.fieldBits ≤ 5 && L.entries.all (fun e => match e with | .hashed .. => false | _ => true) &&
    ways.all (fun w => w.1.start + span w.1.dims ≤ modulus && fine w.1.dims && w.2.all fun l => fine l.2.dims) &&
    decide (ways.Pairwise (waysApart · ·)) &&
    L.risk.reach ≤ 2^72 && (L.risk.fixed.map (·.2)).sum ≤ 2^128 && L.grounded

/-- The compiler of a package chooses the layout, and `fieldBits` weakens the assumption about the hash: `Collides` ignores
    so many bits. The records of a contract have few fields, so 32 are enough. With 161 bits an attacker could find a
    collision, and then the theorem would say nothing. -/
def Layout.plain (L : Layout) : Bool :=
  let spans := L.entries.flatMap Entry.spans
  L.fieldBits ≤ 5 && spans.all low && decide (spans.Pairwise (apart · ·)) &&
    decide (L.entries.filterMap Entry.tag?).Nodup &&
    L.entries.all (Entry.bounded L.tagBytes L.fieldBits)

def Layout.check (L : Layout) : Bool := decide L.named.Nodup && if L.chained then L.chains else L.plain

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
  | .chain first rest, ks, i => Below ks (first.dims.map (·.count) ++ limits rest) ∧ i = 0

/-- Keys of the right number and width, and an existing field. -/
def Layout.Valid (L : Layout) (c : Cell) : Prop :=
  ∃ e, L.entries[c.entry]? = some e ∧ e.Admits c.keys c.field

def encode : List Nat → List Nat → Bytes
  | k::ks, w::ws => write w k ++ encode ks ws
  | _, _ => []

/-- Everything that is hashed on the way to a cell. Direct cells hash nothing. -/
def Layout.preimages [Hash] (L : Layout) (c : Cell) : List Bytes :=
  match L.entries[c.entry]? with
  | some (.hashed tag widths _) => [write L.tagBytes tag ++ encode c.keys widths]
  | some (.chain first rest) => hashes L.slotFirst (first.far c.keys) (links rest (c.keys.drop first.dims.length))
  | _ => []

def hashedSlot (h field : Nat) : Nat := (2^161 ||| h) ^^^ field

def Layout.slot [H : Hash] (L : Layout) (c : Cell) : Nat :=
  match L.entries[c.entry]? with
  | some (.scalar slots) => slots[c.field]?.getD 0
  | some (.direct banks _) => banks[c.field]?.getD 0 + c.keys.headD 0
  | some (.hashed tag widths _) =>
    hashedSlot (H.word (write L.tagBytes tag ++ encode c.keys widths)) c.field
  | some (.chain first rest) => arrive L.slotFirst (first.far c.keys) (links rest (c.keys.drop first.dims.length))
  | none => 0

/-- The hashes on the way to this cell, if any, have been queried or are named. -/
def Layout.Asked [Hash] (L : Layout) (asked : List Bytes) (c : Cell) : Prop :=
  ∀ p ∈ L.preimages c, p ∈ L.named ++ asked

/-- No cell of the layout has this slot. A cell counts if its preimage was hashed in this history. -/
def Layout.Outside [Hash] (L : Layout) (asked : List Bytes) (x : Nat) : Prop :=
  ∀ c, L.Valid c → L.Asked asked c → L.slot c ≠ x

theorem Layout.Asked.mono [Hash] {L : Layout} {a b : List Bytes} {c : Cell} (sub : ∀ p ∈ a, p ∈ b)
    (h : L.Asked a c) : L.Asked b c := fun p hp => by
  rcases List.mem_append.mp (h p hp) with m | m
  · exact List.mem_append_left _ m
  · exact List.mem_append_right _ (sub p m)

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

private structure Layout.Facts (L : Layout) : Prop where
  bits : L.fieldBits ≤ 161
  low : ∀ s ∈ L.entries.flatMap Entry.spans, low s = true
  spans : (L.entries.flatMap Entry.spans).Pairwise (apart · ·)
  tags : (L.entries.filterMap Entry.tag?).Nodup
  bounded : ∀ e ∈ L.entries, e.bounded L.tagBytes L.fieldBits = true

private theorem facts (h : L.plain = true) : L.Facts := by
  unfold Layout.plain at h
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
private theorem hashed_inj (f : L.Facts) {i j t u : Nat} {ws vs : List Nat} {n m : Nat} {ks js : List Nat}
    (hi : L.entries[i]? = some (.hashed t ws n)) (hj : L.entries[j]? = some (.hashed u vs m)) (hk : Fits ks ws) (hl : Fits js vs)
    (eq : write L.tagBytes t ++ encode ks ws = write L.tagBytes u ++ encode js vs) : i = j ∧ ks = js := by
  obtain ⟨tagEq,rest⟩ := List.append_inj eq (by simp)
  have bt := f.bounded _ (List.mem_of_getElem? hi)
  have bu := f.bounded _ (List.mem_of_getElem? hj)
  simp only [Entry.bounded,Bool.and_eq_true,decide_eq_true_eq] at bt bu
  have tag := write_inj bt.1 bu.1 tagEq
  subst tag
  have idx := same_tag f hi hj
  rw [idx,hj] at hi
  cases hi
  exact ⟨idx,encode_inj hk hl rest⟩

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
    (adm : e.Admits c.keys c.field) (dir : e.tag? = none) (f : L.Facts) : ∃ s off, Placed L c e s off := by
  cases e with
  | hashed => contradiction
  | chain first rest =>
    have h := f.bounded _ (List.mem_of_getElem? he)
    simp [Entry.bounded] at h
    obtain ⟨rfl,ok⟩ := h
    obtain ⟨below,hf⟩ := adm
    refine ⟨(first.start,span first.dims),along first.dims c.keys,by simp [Entry.spans,hf],
      by simp [Layout.slot,he,links,arrive,Row.far],along_lt below,?_⟩
    intro d hd _ _ ad eq
    simp only [Layout.slot,he,hd,links,arrive,Row.far] at eq
    have take := along_inj ok ad.1 below (Nat.add_left_cancel eq)
    have lc := below.length
    have ld := ad.1.length
    simp [limits] at lc ld
    rwa [List.take_of_length_le (Nat.le_of_eq ld),List.take_of_length_le (Nat.le_of_eq lc)] at take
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
    L.preimages c = [write L.tagBytes tag ++ encode c.keys ws] ∧
      L.slot c = hashedSlot (H.word (write L.tagBytes tag ++ encode c.keys ws)) c.field :=
  ⟨by simp only [Layout.preimages,he],by simp only [Layout.slot,he]⟩

omit H in
private theorem field_lt (f : L.Facts) {c : Cell} {tag : Nat} {ws : List Nat} {n : Nat}
    (he : L.entries[c.entry]? = some (.hashed tag ws n))
    (adm : (Entry.hashed tag ws n).Admits c.keys c.field) : c.field < 2^L.fieldBits := by
  have := f.bounded _ (List.mem_of_getElem? he)
  simp only [Entry.bounded,Bool.and_eq_true,decide_eq_true_eq] at this
  exact Nat.lt_of_lt_of_le adm.2 this.2

private theorem plain_lt (f : L.Facts) {c : Cell} (v : L.Valid c) : L.slot c < modulus := by
  obtain ⟨e,he,adm⟩ := v
  cases tag : e.tag? with
  | none => obtain ⟨_,_,p⟩ := placed he adm tag f; exact (p.low f he).2
  | some =>
    cases e <;> try contradiction
    rw [(hashed_slot he).2]
    exact hashedSlot_lt (H.lt _) f.bits (field_lt f he adm)

private theorem plain_inj (f : L.Facts) {asked : List Bytes}
    (safe : ¬ Meets H L.risk (L.named ++ asked)) {c d : Cell} (vc : L.Valid c) (vd : L.Valid d)
    (ac : L.Asked asked c) (ad : L.Asked asked d) (eq : L.slot c = L.slot d) : c = d := by
  have ⟨e,he,ae⟩ := vc
  have ⟨g,hg,ag⟩ := vd
  cases te : e.tag? with
  | none =>
    obtain ⟨s,off,p⟩ := placed he ae te f
    cases tg : g.tag? with
    | some =>
      cases g <;> try contradiction
      have clear := (p.low f he).1
      rw [eq,(hashed_slot hg).2,hashedSlot_bit f.bits (field_lt f hg ag)] at clear
      contradiction
    | none =>
      obtain ⟨t,off',q⟩ := placed hg ag tg f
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
    have ⟨hp,sl⟩ := hashed_slot he
    have fc := field_lt f he ae
    cases tg : g.tag? with
    | none =>
      obtain ⟨_,_,q⟩ := placed hg ag tg f
      have clear := (q.low f hg).1
      rw [←eq,sl,hashedSlot_bit f.bits fc] at clear
      contradiction
    | some =>
      cases g <;> try contradiction
      have ⟨hq,sr⟩ := hashed_slot hg
      rw [sl,sr] at eq
      have roots := congrArg (· >>> L.fieldBits) eq
      simp only [root_hashedSlot fc,root_hashedSlot (field_lt f hg ag)] at roots
      have ip := ac _ (by rw [hp]; exact List.mem_cons_self)
      have iq := ad _ (by rw [hq]; exact List.mem_cons_self)
      refine Classical.byContradiction fun ne => safe (.inl ⟨_,ip,_,iq,fun same => ?_,.inl roots⟩)
      have ⟨hi,hk⟩ := hashed_inj f he hg ae.1 ag.1 same
      rw [same] at eq
      have fld : c.field = d.field := xor_cancel eq
      exact ne (by cases c; cases d; simp_all)

/-! ### The scheme of Solidity and Vyper -/

omit H in
private theorem way (none_ : L.entries.all (fun e => match e with | .hashed .. => false | _ => true) = true) {c : Cell}
    (v : L.Valid c) : ∃ e w, L.entries[c.entry]? = some e ∧ e.ways[c.field]? = some w ∧
      Below c.keys (w.1.dims.map (·.count) ++ limits w.2) ∧
      ∀ [H : Hash], L.slot c = arrive L.slotFirst (w.1.far c.keys) (links w.2 (c.keys.drop w.1.dims.length)) ∧
        L.preimages c = hashes L.slotFirst (w.1.far c.keys) (links w.2 (c.keys.drop w.1.dims.length)) := by
  obtain ⟨e,he,adm⟩ := v
  cases e with
  | scalar slots =>
    obtain ⟨ks,hi⟩ := adm
    refine ⟨_,(⟨slots[c.field],[]⟩,[]),he,by simp [Entry.ways,hi],by rw [ks]; trivial,?_⟩
    intro
    exact ⟨by simp [Layout.slot,he,hi,links,arrive,Row.far,along],by simp [Layout.preimages,he,links,hashes]⟩
  | direct banks bits =>
    obtain ⟨⟨k,ks,hk⟩,hi⟩ := adm
    refine ⟨_,(⟨banks[c.field],[⟨2^bits,1,0⟩]⟩,[]),he,by simp [Entry.ways,hi],by rw [ks]; exact ⟨hk,trivial⟩,?_⟩
    intro
    exact ⟨by simp [Layout.slot,he,hi,ks,links,arrive,Row.far,along],by simp [Layout.preimages,he,links,hashes]⟩
  | hashed => exact absurd (List.all_eq_true.mp none_ _ (List.mem_of_getElem? he)) (by simp)
  | chain first rest =>
    refine ⟨_,(first,rest),he,by simp [Entry.ways,adm.2],adm.1,?_⟩
    intro
    exact ⟨by simp only [Layout.slot,he],by simp only [Layout.preimages,he]⟩

private structure Layout.Ways (L : Layout) : Prop where
  none_ : L.entries.all (fun e => match e with | .hashed .. => false | _ => true) = true
  each : ∀ w ∈ L.entries.flatMap Entry.ways, w.1.start + span w.1.dims ≤ modulus ∧ fine w.1.dims = true ∧
    ∀ l ∈ w.2, fine l.2.dims = true
  apart : (L.entries.flatMap Entry.ways).Pairwise (waysApart · ·)
  reach : L.risk.reach ≤ modulus

omit H in
private theorem chain_facts (h : L.chains = true) : L.Ways := by
  unfold Layout.chains at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have h := h.1
  refine ⟨h.1.1.1.1.2,fun w m => ?_,h.1.1.2,Nat.le_trans h.1.2 (by decide)⟩
  have := List.all_eq_true.mp h.1.1.1.2 w m
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at this
  exact ⟨this.1.1,this.1.2,this.2⟩

private theorem chain_lt (f : L.Ways) {c : Cell} (v : L.Valid c) : L.slot c < modulus := by
  obtain ⟨e,w,he,hw,low,is⟩ := way f.none_ v
  rw [is.1]
  exact arrive_lt (Nat.lt_of_lt_of_le (Row.far_lt low)
    (f.each w (List.mem_flatMap.mpr ⟨e,List.mem_of_getElem? he,List.mem_of_getElem? hw⟩)).1) _

omit H in
private theorem reach_mem {ls ms : List Link} (sub : ∀ l ∈ ls, l ∈ ms) : reach ls ≤ reach ms := by
  have one {l : Link} (m : l ∈ ms) : l.2.start + span l.2.dims ≤ reach ms := by
    clear sub
    induction ms with
    | nil => cases m
    | cons k ms ih =>
      rcases List.mem_cons.mp m with rfl | m
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)
  induction ls with
  | nil => exact Nat.zero_le _
  | cons l ls ih => exact Nat.max_le.mpr ⟨one (sub l List.mem_cons_self),ih fun k m => sub k (List.mem_cons_of_mem _ m)⟩

private theorem chain_inj (f : L.Ways) {asked : List Bytes} (safe : ¬ Meets H L.risk (L.named ++ asked)) {c d : Cell} (vc : L.Valid c)
    (vd : L.Valid d) (ac : L.Asked asked c) (ad : L.Asked asked d) (eq : L.slot c = L.slot d) : c = d := by
  obtain ⟨e,v,he,hv,low,is⟩ := way f.none_ vc
  obtain ⟨g,w,hg,hw,low',is'⟩ := way f.none_ vd
  have mv : v ∈ L.entries.flatMap Entry.ways := List.mem_flatMap.mpr ⟨e,List.mem_of_getElem? he,List.mem_of_getElem? hv⟩
  have mw : w ∈ L.entries.flatMap Entry.ways := List.mem_flatMap.mpr ⟨g,List.mem_of_getElem? hg,List.mem_of_getElem? hw⟩
  -- both ways have the same numbers
  have same : v.1.far c.keys = w.1.far d.keys ∧
      links v.2 (c.keys.drop v.1.dims.length) = links w.2 (d.keys.drop w.1.dims.length) := by
    rw [is.1,is'.1] at eq
    unfold Layout.Asked at ac ad
    rw [is.2] at ac
    rw [is'.2] at ad
    have within {u : Row × List Link} {ks : List Nat} (m : u ∈ L.entries.flatMap Entry.ways)
        (low : Below ks (u.1.dims.map (·.count) ++ limits u.2)) (far : L.risk.reach ≠ 0) : L.risk.Within (u.1.far ks) := by
      refine ⟨begins u,?_,Nat.le_add_right _ _,Row.far_lt low⟩
      change _ ∈ (if L.risk.reach = 0 then [] else _)
      rw [ite_eq_right far]
      exact List.mem_map.mpr ⟨u,m,rfl⟩
    have small {u : Row × List Link} {ks : List Nat} (m : u ∈ L.entries.flatMap Entry.ways)
        (low : Below ks (u.1.dims.map (·.count) ++ limits u.2)) :
        ∀ x ∈ links u.2 (ks.drop u.1.dims.length), x.2 < L.risk.reach := fun x mx =>
      Nat.lt_of_lt_of_le (links_reach low.drop x mx) (reach_mem fun l ml => List.mem_flatMap.mpr ⟨u,m,ml⟩)
    by_cases far : L.risk.reach = 0
    · -- no way has a hash
      have nil {u : Row × List Link} {ks : List Nat} (m : u ∈ L.entries.flatMap Entry.ways)
          (low : Below ks (u.1.dims.map (·.count) ++ limits u.2)) : links u.2 (ks.drop u.1.dims.length) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun x mx => by have := small m low x mx; omega
      rw [nil mv low,nil mw low'] at eq ⊢
      exact ⟨eq,rfl⟩
    · exact arrive_inj safe f.reach (within mv low far) (within mw low' far)
        (Nat.lt_of_lt_of_le (Row.far_lt low) (f.each v mv).1) (Nat.lt_of_lt_of_le (Row.far_lt low') (f.each w mw).1) _
        (Nat.le_refl _) (small mv low) (small mw low') ac ad eq
  -- so they are the same way
  have differ {u x : Row × List Link} {ks js : List Nat} (h : waysApart u x = true)
      (low : Below ks (u.1.dims.map (·.count) ++ limits u.2)) (low' : Below js (x.1.dims.map (·.count) ++ limits x.2))
      (a : u.1.far ks = x.1.far js) (b : links u.2 (ks.drop u.1.dims.length) = links x.2 (js.drop x.1.dims.length)) : False := by
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact dimsApart_ne h low low' a
    · exact linksApart_ne h low.drop low'.drop b
  obtain ⟨inside,across⟩ := List.pairwise_flatMap.mp f.apart
  by_cases idx : c.entry = d.entry
  · rw [idx,hg] at he
    cases he
    by_cases fld : c.field = d.field
    · rw [fld,hw] at hv
      cases hv
      have ok := f.each v mv
      have keys : c.keys = d.keys := by
        have front := along_inj ok.2.1 low low' (Nat.add_left_cancel same.1)
        have back := links_inj ok.2.2 low.drop low'.drop same.2
        rw [← List.take_append_drop v.1.dims.length c.keys,front,back,List.take_append_drop]
      cases c; cases d; simp_all
    · exact ((pairwise_index (inside _ (List.mem_of_getElem? hg)) hv hw fld).elim
        (differ · low low' same.1 same.2) (differ · low' low same.1.symm same.2.symm)).elim
  · have ma := List.mem_of_getElem? hv
    have mb := List.mem_of_getElem? hw
    exact ((pairwise_index across he hg idx).elim
      (fun h => differ (h _ ma _ mb) low low' same.1 same.2)
      (fun h => differ (h _ mb _ ma) low' low same.1.symm same.2.symm)).elim

/-! ### Both schemes -/

omit H in
private theorem schemes (wf : L.WellFormed) : L.Ways ∨ L.Facts := by
  unfold Layout.WellFormed Layout.check at wf
  rw [Bool.and_eq_true] at wf
  replace wf := wf.2
  split at wf
  · exact .inl (chain_facts wf)
  · exact .inr (facts wf)

theorem Layout.slot_lt (wf : L.WellFormed) {c : Cell} (v : L.Valid c) : L.slot c < modulus :=
  (schemes wf).elim (chain_lt · v) (plain_lt · v)

/-- For every hash: cells whose preimages do not collide never alias. -/
theorem Layout.slot_inj (wf : L.WellFormed) {asked : List Bytes}
    (safe : ¬ Collides H L.risk asked) {c d : Cell} (vc : L.Valid c) (vd : L.Valid d)
    (ac : L.Asked asked c) (ad : L.Asked asked d) (eq : L.slot c = L.slot d) : c = d :=
  have meets : ¬ Meets H L.risk (L.named ++ asked) := fun h => safe (.inl h)
  (schemes wf).elim (chain_inj · meets vc vd ac ad eq) (plain_inj · meets vc vd ac ad eq)

theorem Layout.slot_eq_iff (wf : L.WellFormed) {asked : List Bytes}
    (safe : ¬ Collides H L.risk asked) {c d : Cell} (vc : L.Valid c) (vd : L.Valid d)
    (ac : L.Asked asked c) (ad : L.Asked asked d) : L.slot c = L.slot d ↔ c = d :=
  ⟨Layout.slot_inj wf safe vc vd ac ad,fun h => h ▸ rfl⟩

end
end Hence.Core.Storage
