import Hence.Core.Exec.Package

/-! From storage slots to tables. The layout is applied backwards to the slot
terms of a leaf. A read or write at any other slot is refused, so a hidden
write can never pass. The hash disappears here, together with the assumption
that the history has no collision. -/
namespace Hence.Core.Exec
open EVM World World.Execution

/-- A storage cell with symbolic keys. -/
structure Spot where
  entry : Nat
  keys : List W
  field : Nat
  deriving Repr, DecidableEq

def W.top (path : List Fact) (w : W) : Nat := (w.range path 8).2

/-- The key that shares the first word with a tag of 12 bytes. -/
def splitTag (path : List Fact) (tag : Nat) : W → Option W
  | .lit n => if n % modulus / 2^160 = tag then some (.lit (n % modulus % 2^160)) else none
  | .bin .or (.lit t) k | .bin .or k (.lit t) | .bin .add (.lit t) k | .bin .add k (.lit t) =>
    if t % modulus = tag * 2^160 ∧ k.top path < 2^160 then some k else none
  | k => if tag = 0 ∧ k.top path < 2^160 then some k else none

def W.items : W → Option (List W)
  | .nil => some []
  | .cons a b => b.items.map (a :: ·)
  | _ => none

/-- The keys of a preimage, if it has the shape the layout prescribes. -/
def keysOf (path : List Fact) (tagBytes tag : Nat) (widths : List Nat) (args : W) :
    Option (List W) :=
  match args.items with
  | some (h :: rest) =>
    if tagBytes = 32 ∧ h.num? = some tag ∧ widths = rest.map (fun _ => 32) then some rest else
    if tagBytes = 12 ∧ widths = 20 :: rest.map (fun _ => 32) then
      (splitTag path tag h).map (· :: rest)
    else none
  | _ => none

def hashSpot (L : Storage.Layout) (path : List Fact) (args : W) (field : Nat) : Option Spot :=
  L.entries.zipIdx.findSome? fun
    | (.hashed tag widths fields,i) =>
      if field < fields then (keysOf path L.tagBytes tag widths args).map (⟨i,·,field⟩) else none
    | _ => none

/-- The key of a direct bank. -/
def bankKey (path : List Fact) (bank bits : Nat) : W → Option W
  | .lit n => if bank ≤ n % modulus ∧ n % modulus < bank + 2^bits then
      some (.lit (n % modulus - bank)) else none
  | .bin .add (.lit b) k | .bin .add k (.lit b) =>
    if b % modulus = bank ∧ k.top path < 2^bits ∧ bank + 2^bits ≤ modulus then some k else none
  | .bin .or (.lit b) k | .bin .or k (.lit b) =>
    if b % modulus = bank ∧ bank % 2^bits = 0 ∧ k.top path < 2^bits then some k else none
  | k => if bank = 0 ∧ k.top path < 2^bits then some k else none

def lowSpot (L : Storage.Layout) (path : List Fact) (k : W) : Option Spot :=
  L.entries.zipIdx.findSome? fun
    | (.scalar slots,i) => slots.zipIdx.findSome? fun (slot,f) =>
      if k.num? = some slot then some ⟨i,[],f⟩ else none
    | (.direct banks bits,i) => banks.zipIdx.findSome? fun (bank,f) =>
      (bankKey path bank bits k).map fun q => ⟨i,[q],f⟩
    | _ => none

/-- The preimage and the field offset of a hashed slot. -/
def slotHash : W → Option (W × Nat)
  | .bin .or (.lit b) (.hash args) | .bin .or (.hash args) (.lit b) =>
    if b % modulus = 2^161 then some (args,0) else none
  | .bin .xor (.bin .or (.lit b) (.hash args)) (.lit f)
  | .bin .xor (.lit f) (.bin .or (.lit b) (.hash args))
  | .bin .xor (.bin .or (.hash args) (.lit b)) (.lit f)
  | .bin .xor (.lit f) (.bin .or (.hash args) (.lit b)) =>
    if b % modulus = 2^161 then some (args,f % modulus) else none
  | _ => none

/-- The indices of a row that this distance has. -/
def rowKeys (r : Storage.Row) (k : W) : Option (List W) :=
  if r.dims = [] ∧ k.num? = some r.start then some [] else none

/-- The hash in a slot, and what is added to it. -/
def hashPlus (path : List Fact) : Nat → W → Option (W × W)
  | _, .hash args => some (args,.lit 0)
  | _, .bin .add (.hash args) k | _, .bin .add k (.hash args) => some (args,k)
  | n+1, .var i => (named path i).bind (hashPlus path n)
  | _, _ => none

/-- The keys on a way in the scheme of Solidity and Vyper, read from its end on. The last link comes first. -/
def wayKeys (path : List Fact) (asks : List W) (slotFirst : Bool) (first : Storage.Row) : List Storage.Link → W → Option (List W)
  | [], k => rowKeys first k
  | (w,r)::ls, k => do
    let (args,far) ← hashPlus path 4 k
    if args ∉ asks then none else
    let later ← rowKeys r far
    match w, args.items with
    | some 32, some [a,b] =>
      let front ← wayKeys path asks slotFirst first ls (if slotFirst then a else b)
      return front ++ (if slotFirst then b else a) :: later
    | none, some [a] => return (← wayKeys path asks slotFirst first ls a) ++ later
    | _, _ => none

def chainSpot (L : Storage.Layout) (path : List Fact) (asks : List W) (k : W) : Option Spot :=
  L.entries.zipIdx.findSome? fun
    | (.chain first rest,i) => (wayKeys path asks L.slotFirst first rest.reverse k).map (⟨i,·,0⟩)
    | _ => none

def spotOf (L : Storage.Layout) (path : List Fact) (asks : List W) (k : W) : Option Spot :=
  match slotHash k with
  | some (args,f) => if args ∈ asks then hashSpot L path args f else none
  | none => match lowSpot L path k with
    | some c => some c
    | none => chainSpot L path asks k

variable [H : Hash] {σ : Val} {path : List Fact} {L : Storage.Layout} {asks : List W}

def Spot.cell (σ : Val) (c : Spot) : Storage.Cell := ⟨c.entry,c.keys.map (W.den σ),c.field⟩

theorem W.top_le (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) (w : W) : w.den σ ≤ w.top path :=
  (w.range_has wf holds 8).2

omit H in
theorem or_add {a b n : Nat} (ha : a % 2^n = 0) (hb : b < 2^n) : a ||| b = a + b := by
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  exact (Nat.two_pow_add_eq_or_of_lt hb k).symm

omit H in
theorem write_tag {tag k : Nat} (small : k < 2^160) :
    write 32 (tag*2^160+k) = write 12 tag ++ write 20 k := by
  rw [show (32:Nat) = 12+20 from rfl,write_append,show (256:Nat)^20 = 2^160 by decide,
    Nat.mul_comm,Nat.mul_add_div (by decide),Nat.div_eq_of_lt small,Nat.add_zero,
    ← write_mod 20 (2^160*tag+k),show (256:Nat)^20 = 2^160 by decide,Nat.mul_add_mod,
    Nat.mod_eq_of_lt small]

theorem splitTag_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) {tag : Nat} {w k : W}
    (h : splitTag path tag w = some k) :
    w.den σ = tag*2^160 + k.den σ ∧ k.den σ < 2^160 := by
  have joined {t : Nat} {k : W} (c : t % modulus = tag * 2^160 ∧ k.top path < 2^160) :
      k.den σ < 2^160 ∧ (t % modulus ||| k.den σ) = tag*2^160 + k.den σ ∧
      (k.den σ ||| t % modulus) = tag*2^160 + k.den σ ∧
      (t % modulus + k.den σ) % modulus = tag*2^160 + k.den σ ∧
      (k.den σ + t % modulus) % modulus = tag*2^160 + k.den σ := by
    have small := Nat.lt_of_le_of_lt (k.top_le wf holds) c.2
    have lt : t % modulus < modulus := Nat.mod_lt _ (by decide)
    have e : (t % modulus ||| k.den σ) = tag*2^160 + k.den σ := by
      rw [c.1]; exact or_add (Nat.mul_mod_left _ _) small
    refine ⟨small,e,by rw [Nat.or_comm]; exact e,?_,?_⟩
    all_goals
      have : tag * 2^160 + k.den σ < modulus := by
        rw [← e]; exact Nat.or_lt_two_pow lt (W.den_lt wf k)
      try rw [Nat.add_comm (k.den σ)]
      rw [c.1,Nat.mod_eq_of_lt this]
  unfold splitTag at h
  split at h
  · next n =>
    split at h <;> cases h
    next e =>
    have lt : n % modulus % 2^160 < 2^160 := Nat.mod_lt _ (by decide)
    rw [W.den,W.den,Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide)),← e]
    exact ⟨by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm,lt⟩
  · split at h <;> cases h
    next c => have j := joined c; exact ⟨by rw [W.den]; exact j.2.1,j.1⟩
  · split at h <;> cases h
    next c => have j := joined c; exact ⟨by rw [W.den]; exact j.2.2.1,j.1⟩
  · split at h <;> cases h
    next c => have j := joined c; exact ⟨by rw [W.den]; exact j.2.2.2.1,j.1⟩
  · split at h <;> cases h
    next c => have j := joined c; exact ⟨by rw [W.den]; exact j.2.2.2.2,j.1⟩
  · split at h <;> cases h
    next c =>
    refine ⟨?_,Nat.lt_of_le_of_lt (W.top_le wf holds _) c.2⟩
    rw [c.1,Nat.zero_mul,Nat.zero_add]

theorem items_den {w : W} {l : List W} (h : w.items = some l) :
    w.bytes σ = l.flatMap fun a => write 32 (a.den σ) := by
  induction w generalizing l with
  | nil => cases h; rfl
  | cons a b _ ih =>
    simp only [W.items,Option.map_eq_some_iff] at h
    obtain ⟨r,e,rfl⟩ := h
    rw [W.bytes,ih e,List.flatMap_cons]
  | _ => cases h

theorem encode_words (wf : σ.WF) (l : List W) :
    Storage.encode (l.map (W.den σ)) (l.map fun _ => 32) = (l.flatMap fun a => write 32 (a.den σ)) ∧
    Storage.Fits (l.map (W.den σ)) (l.map fun _ => 32) := by
  induction l with
  | nil => exact ⟨rfl,trivial⟩
  | cons a l ih => exact ⟨by simp only [List.map_cons,Storage.encode,ih.1,List.flatMap_cons],
      W.den_lt wf a,ih.2⟩

theorem keysOf_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) {tb tag : Nat} {widths : List Nat}
    {args : W} {ks : List W} (h : keysOf path tb tag widths args = some ks) :
    args.bytes σ = write tb tag ++ Storage.encode (ks.map (W.den σ)) widths ∧
      Storage.Fits (ks.map (W.den σ)) widths := by
  unfold keysOf at h
  split at h
  · next x rest e =>
    rw [items_den e,List.flatMap_cons]
    have words := encode_words wf rest
    split at h
    · next c =>
      cases h
      obtain ⟨rfl,n,rfl⟩ := c
      rw [num_den (ρ := σ) n,words.1]
      exact ⟨rfl,words.2⟩
    split at h
    · next c =>
      obtain ⟨rfl,rfl⟩ := c
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k,sp,rfl⟩ := h
      have := splitTag_den wf holds sp
      rw [this.1,write_tag this.2,List.map_cons,Storage.encode,words.1,List.append_assoc]
      exact ⟨rfl,this.2,words.2⟩
    · contradiction
  · contradiction

/-- What a recognized slot is. -/
structure Spot.Is (L : Storage.Layout) (σ : Val) (k : W) (c : Spot) : Prop where
  slot : L.slot (c.cell σ) = k.den σ
  valid : L.Valid (c.cell σ)
  asked : L.Asked σ.asked (c.cell σ)

theorem hashSpot_is (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) {args : W} {field : Nat} {c : Spot}
    (ask : args.bytes σ ∈ σ.asked) (h : hashSpot L path args field = some c) {k : W}
    (eq : k.den σ = Storage.hashedSlot (H.word (args.bytes σ)) field) : c.Is L σ k := by
  obtain ⟨⟨e,i⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some h
  have at_ := List.mem_zipIdx_iff_getElem?.mp mem
  split at hit
  · next tag widths fields i eq' =>
    cases eq'
    split at hit
    · next lt =>
      simp only [Option.map_eq_some_iff] at hit
      obtain ⟨ks,ok,rfl⟩ := hit
      have ⟨b,fit⟩ := keysOf_den wf holds ok
      refine ⟨?_,⟨_,at_,fit,lt⟩,?_⟩
      · rw [eq,b]
        simp only [Storage.Layout.slot,Spot.cell]
        rw [at_]
      · intro p hp
        simp only [Storage.Layout.preimages,Spot.cell] at hp
        rw [at_] at hp
        rw [List.mem_singleton.mp hp,← b]; exact ask
    · contradiction
  · contradiction

theorem bankKey_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) {bank bits : Nat} {w k : W}
    (h : bankKey path bank bits w = some k) : w.den σ = bank + k.den σ ∧ k.den σ < 2^bits := by
  unfold bankKey at h
  split at h
  · next n =>
    split at h <;> cases h
    next e =>
    rw [W.den,W.den,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by decide)))]
    omega
  · split at h <;> cases h
    next c =>
    have := Nat.lt_of_le_of_lt (W.top_le wf holds k) c.2.1
    refine ⟨?_,this⟩
    simp only [W.den,Bin.eval]
    rw [c.1,Nat.mod_eq_of_lt (by omega)]
  · split at h <;> cases h
    next c =>
    have := Nat.lt_of_le_of_lt (W.top_le wf holds k) c.2.1
    refine ⟨?_,this⟩
    simp only [W.den,Bin.eval]
    rw [c.1,Nat.mod_eq_of_lt (by omega),Nat.add_comm]
  · split at h <;> cases h
    next c =>
    have := Nat.lt_of_le_of_lt (W.top_le wf holds k) c.2.2
    refine ⟨?_,this⟩
    simp only [W.den,Bin.eval]
    rw [c.1]; exact or_add c.2.1 this
  · split at h <;> cases h
    next c =>
    have := Nat.lt_of_le_of_lt (W.top_le wf holds k) c.2.2
    refine ⟨?_,this⟩
    simp only [W.den,Bin.eval]
    rw [c.1,Nat.or_comm]; exact or_add c.2.1 this
  · split at h <;> cases h
    next c => exact ⟨by rw [c.1,Nat.zero_add],Nat.lt_of_le_of_lt (W.top_le wf holds _) c.2⟩

theorem lowSpot_is (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) {k : W} {c : Spot}
    (h : lowSpot L path k = some c) : c.Is L σ k := by
  obtain ⟨⟨e,i⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some h
  have at_ := List.mem_zipIdx_iff_getElem?.mp mem
  split at hit
  · next slots i eq' =>
    cases eq'
    obtain ⟨⟨slot,f⟩,mem',hit⟩ := List.exists_of_findSome?_eq_some hit
    have at' := List.mem_zipIdx_iff_getElem?.mp mem'
    dsimp only at hit
    split at hit <;> cases hit
    next n =>
    refine ⟨?_,⟨_,at_,rfl,(List.getElem?_eq_some_iff.mp at').1⟩,?_⟩
    · simp only [Storage.Layout.slot,Spot.cell]
      rw [at_]; dsimp only; rw [at',num_den (ρ := σ) n]; rfl
    · intro p hp
      simp only [Storage.Layout.preimages,Spot.cell] at hp
      rw [at_] at hp; cases hp
  · next banks bits i eq' =>
    cases eq'
    obtain ⟨⟨bank,f⟩,mem',hit⟩ := List.exists_of_findSome?_eq_some hit
    have at' := List.mem_zipIdx_iff_getElem?.mp mem'
    simp only [Option.map_eq_some_iff] at hit
    obtain ⟨q,ok,rfl⟩ := hit
    have ⟨b,lt⟩ := bankKey_den wf holds ok
    refine ⟨?_,⟨_,at_,⟨_,rfl,lt⟩,(List.getElem?_eq_some_iff.mp at').1⟩,?_⟩
    · simp only [Storage.Layout.slot,Spot.cell]
      rw [at_]; dsimp only; rw [at',b]; rfl
    · intro p hp
      simp only [Storage.Layout.preimages,Spot.cell] at hp
      rw [at_] at hp; cases hp
  · contradiction

theorem slotHash_den {k args : W} {f : Nat} (h : slotHash k = some (args,f)) :
    k.den σ = Storage.hashedSlot (H.word (args.bytes σ)) f := by
  unfold slotHash at h
  split at h
  all_goals first
    | contradiction
    | (split at h <;> cases h
       next e =>
       simp only [W.den,Bin.eval,Storage.hashedSlot,Nat.xor_zero,e]
       try rw [Nat.or_comm]
       try rw [Nat.xor_comm]
       done)
    | (split at h <;> cases h
       next e =>
       simp only [W.den,Bin.eval,Storage.hashedSlot,Nat.xor_zero,e]
       first | rfl | (rw [Nat.or_comm]) | (rw [Nat.xor_comm]) | (rw [Nat.xor_comm,Nat.or_comm]))

theorem rowKeys_den {r : Storage.Row} {k : W} {ks : List W} (h : rowKeys r k = some ks) :
    ks = [] ∧ r.dims = [] ∧ k.den σ = r.start := by
  unfold rowKeys at h
  split at h <;> cases h
  next c => exact ⟨rfl,c.1,num_den c.2⟩

theorem hashPlus_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) {args far : W} {n : Nat} {k : W} (h : hashPlus path n k = some (args,far)) :
    k.den σ = (H.word (args.bytes σ) + far.den σ) % modulus := by
  have plain : (W.hash args).den σ = (H.word (args.bytes σ) + (W.lit 0).den σ) % modulus := by
    rw [W.den,W.den,Nat.zero_mod,Nat.add_zero,Nat.mod_eq_of_lt (H.lt _)]
  have turned : (W.bin .add far (.hash args)).den σ = (H.word (args.bytes σ) + far.den σ) % modulus := by
    rw [W.den,W.den,Bin.eval,Nat.add_comm]
  induction n generalizing k with
  | zero =>
    unfold hashPlus at h
    split at h
    · cases h; exact plain
    · cases h; rfl
    · cases h; exact turned
    · next no => cases no
    · cases h
  | succ n ih =>
    unfold hashPlus at h
    split at h
    · cases h; exact plain
    · cases h; rfl
    · cases h; exact turned
    · next same =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases same
      rw [W.den,named_den holds e]
      exact ih h
    · cases h

/-- What the keys on a way say. -/
theorem wayKeys_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) (asked : ∀ a ∈ asks, a.bytes σ ∈ σ.asked) {f : Bool}
    {first : Storage.Row} : ∀ {ls : List Storage.Link} {k : W} {ks : List W}, wayKeys path asks f first ls k = some ks →
      Storage.Below (ks.map (W.den σ)) (first.dims.map (·.count) ++ Storage.limits ls.reverse) ∧
      Storage.arrive f (first.far (ks.map (W.den σ))) (Storage.links ls.reverse ((ks.map (W.den σ)).drop first.dims.length)) = k.den σ ∧
      ∀ p ∈ Storage.hashes f (first.far (ks.map (W.den σ))) (Storage.links ls.reverse ((ks.map (W.den σ)).drop first.dims.length)),
        p ∈ σ.asked := by
  intro ls
  induction ls with
  | nil =>
    intro k ks h
    have ⟨a,b,c⟩ := rowKeys_den (σ := σ) (h : rowKeys first k = some ks)
    subst a
    refine ⟨by rw [b]; trivial,?_,nofun⟩
    change first.start + Storage.along first.dims [] = _
    rw [b,c]; rfl
  | cons l ls ih =>
    intro k ks h
    obtain ⟨w,r⟩ := l
    simp only [wayKeys,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨args,far⟩,split_,h⟩ := h
    have slot := hashPlus_den wf holds split_
    dsimp only at h
    split at h
    · cases h
    next mem =>
    have known := asked _ (Classical.not_not.mp mem)
    obtain ⟨later,row,h⟩ := Option.bind_eq_some_iff.mp h
    have ⟨none_,flat,start⟩ := rowKeys_den (σ := σ) row
    subst none_
    -- one link more at the end
    have more {here : W} {front own : List W} {key : EVM.Bytes} (e : wayKeys path asks f first ls here = some front)
        (low : Storage.Below (own.map (W.den σ)) (Storage.limits [(w,r)]))
        (link : Storage.links [(w,r)] (own.map (W.den σ)) = [(key,r.start)])
        (bytes : args.bytes σ = Storage.joined f (here.den σ) key) :
        Storage.Below ((front ++ own).map (W.den σ)) (first.dims.map (·.count) ++ Storage.limits ((w,r)::ls).reverse) ∧
        Storage.arrive f (first.far ((front ++ own).map (W.den σ)))
          (Storage.links ((w,r)::ls).reverse (((front ++ own).map (W.den σ)).drop first.dims.length)) = k.den σ ∧
        ∀ p ∈ Storage.hashes f (first.far ((front ++ own).map (W.den σ)))
          (Storage.links ((w,r)::ls).reverse (((front ++ own).map (W.den σ)).drop first.dims.length)), p ∈ σ.asked := by
      have ⟨a,b,c⟩ := ih e
      have same : first.far ((front ++ own).map (W.den σ)) = first.far (front.map (W.den σ)) := by
        rw [List.map_append]; exact congrArg (first.start + ·) (Storage.along_append a _)
      have rest : ((front ++ own).map (W.den σ)).drop first.dims.length =
          (front.map (W.den σ)).drop first.dims.length ++ own.map (W.den σ) := by
        rw [List.map_append]
        refine List.drop_append_of_le_length ?_
        rw [a.length,List.length_append,List.length_map]; exact Nat.le_add_right _ _
      rw [same,rest,List.reverse_cons,Storage.links_append _ a.drop,link,Storage.arrive_snoc,Storage.hashes_snoc,b,← bytes]
      refine ⟨?_,?_,fun p mp => ?_⟩
      · rw [List.map_append,Storage.limits_append,← List.append_assoc]; exact a.append low
      · rw [slot,start]
      · rcases List.mem_append.mp mp with mp | mp
        · exact c p mp
        · rw [List.mem_singleton.mp mp]; exact known
    have far0 (js : List Nat) : r.far js = r.start := by
      unfold Storage.Row.far
      rw [flat]
      cases js <;> rfl
    split at h
    · next a b items _ =>
      obtain ⟨front,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      refine more (key := write 32 ((if f then b else a).den σ)) e ?_ ?_ ?_
      · simp only [Storage.limits,flat]; exact ⟨W.den_lt wf _,trivial⟩
      · simp only [Storage.links,far0]; rfl
      · rw [items_den items]
        unfold Storage.joined
        cases f <;> simp
    · next a items _ =>
      obtain ⟨front,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      refine more (key := []) e ?_ ?_ ?_
      · simp only [Storage.limits,flat]; trivial
      · simp only [Storage.links,far0]
      · rw [items_den items]
        unfold Storage.joined
        cases f <;> simp
    · cases h

theorem chainSpot_is (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) (asked : ∀ a ∈ asks, a.bytes σ ∈ σ.asked) {k : W} {c : Spot}
    (h : chainSpot L path asks k = some c) : c.Is L σ k := by
  obtain ⟨⟨e,i⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some h
  have at_ := List.mem_zipIdx_iff_getElem?.mp mem
  split at hit
  · next first rest i eq' =>
    cases eq'
    obtain ⟨ks,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
    have ⟨a,b,c⟩ := wayKeys_den wf holds asked ok
    rw [List.reverse_reverse] at a b c
    refine ⟨?_,⟨_,at_,a,rfl⟩,?_⟩
    · simp only [Storage.Layout.slot,Spot.cell]
      rw [at_]; exact b
    · intro p hp
      simp only [Storage.Layout.preimages,Spot.cell] at hp
      rw [at_] at hp; exact c p hp
  · contradiction

theorem spotOf_is (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ)
    (asked : ∀ a ∈ asks, a.bytes σ ∈ σ.asked) {k : W} {c : Spot}
    (h : spotOf L path asks k = some c) : c.Is L σ k := by
  unfold spotOf at h
  split at h
  · next args f e =>
    split at h
    · next m => exact hashSpot_is wf holds (asked _ m) h (slotHash_den e)
    · contradiction
  · split at h
    · next low => cases h; exact lowSpot_is wf holds low
    · exact chainSpot_is wf holds asked h

end Hence.Core.Exec
