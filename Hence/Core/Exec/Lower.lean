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

/-- A term as a sum of words with constant factors and a constant, both modulo `2^256`. Names are followed. -/
def linear (path : List Fact) : Nat → W → Option (List (W × Nat) × Nat)
  | _, .lit n => some ([],n % modulus)
  | n+1, .bin .add a b => match linear path n a, linear path n b with
    | some (x,c), some (y,d) => some (x ++ y,c + d)
    | _, _ => none
  | n+1, .bin .mul (.lit t) a | n+1, .bin .mul a (.lit t) =>
    (linear path n a).map fun (x,c) => (x.map fun (v,k) => (v,k * (t % modulus)),c * (t % modulus))
  | n+1, .bin .shl (.lit t) a => if t % modulus < 256 then
      (linear path n a).map fun (x,c) => (x.map fun (v,k) => (v,k * 2^(t % modulus)),c * 2^(t % modulus))
    else none
  | n+1, .var i => match named path i with
    | some v => linear path n v
    | none => some ([(.var i,1)],0)
  | _, w => some ([(w,1)],0)

/-- The first word with this factor, and the others. -/
def pickFactor (s : Nat) : List (W × Nat) → Option (W × List (W × Nat))
  | [] => none
  | (w,t)::x => if t = s then some (w,x) else (pickFactor s x).map fun (v,r) => (v,(w,t)::r)

/-- The indices of these dimensions in a sum of words and a constant: a word whose factor is the stride and whose bound the
    path shows, or a number that the constant gives. -/
def indicesOf (path : List Fact) : List Storage.Dim → List (W × Nat) → Nat → Option (List W)
  | [], [], 0 => some []
  | [], _, _ => none
  | d::ds, x, rem =>
    if d.start ≤ rem then
      match pickFactor d.stride x with
      | some (w,r) => if w.top path < d.count then (indicesOf path ds r (rem - d.start)).map (w :: ·) else none
      | none =>
        let q := (rem - d.start) / d.stride
        if q < d.count ∧ q < modulus then (indicesOf path ds x (rem - d.start - q * d.stride)).map (.lit q :: ·) else none
    else none

private def addFactor (w : W) (k : Nat) : List (W × Nat) → List (W × Nat)
  | [] => [(w,k)]
  | (v,j)::xs => if w = v then (v,k+j)::xs else (v,j)::addFactor w k xs

private def groupedFactors : List (W × Nat) → List (W × Nat)
  | [] => []
  | (w,k)::xs => if k = 0 then groupedFactors xs else addFactor w k (groupedFactors xs)

/-- Keep distinct dimensions of a diagonal access such as a[i][i]. Only combine
    repeated terms if the original layout lookup failed, e.g. i + i for stride 2. -/
private def matchRow (path : List Fact) (ds : List Storage.Dim) (xs : List (W × Nat)) (rem : Nat) :=
  match indicesOf path ds xs rem with
  | some keys => some keys
  | none => indicesOf path ds (groupedFactors xs) rem

/-- The indices of a row that this distance has. -/
def rowKeys (path : List Fact) (r : Storage.Row) (k : W) : Option (List W) := do
  let (x,c) ← linear path 8 k
  if r.start ≤ c ∧ (x.map fun p => p.2 * p.1.top path).sum + c < modulus then matchRow path r.dims x (c - r.start) else none

/-- Words that the code hashes, all of them constants. -/
def W.ofWords : List Nat → W
  | [] => .nil
  | w :: ws => .cons (.lit w) (W.ofWords ws)

/-- The bytes split into words of 32, read from the left. -/
def wordsOf (b : EVM.Bytes) : List Nat := (List.range (b.length / 32)).map fun i => EVM.read 32 ((b.drop (32*i)).take 32)

/-- The named inputs of a layout that consist of whole words, as the words that the code hashes, with their keccak. The code
    holds the keccak as a constant. -/
def namedWords (L : Storage.Layout) : List (W × Nat) :=
  L.named.filterMap fun b =>
    let ws := wordsOf b
    if (ws.flatMap fun w => write 32 (w % modulus)) = b then some (W.ofWords ws,EVM.keccak b) else none

/-- The hash in a slot, and what is added to it. A constant can be the keccak of a named input, with something added. -/
def hashPlus (known : List (W × Nat)) (path : List Fact) : Nat → W → Option (W × W)
  | _, .hash args => some (args,.lit 0)
  | n+1, .bin .add a b => match hashPlus known path n a with
    | some (args,f) => some (args,.bin .add f b)
    | none => (hashPlus known path n b).map fun (args,f) => (args,.bin .add a f)
  | n+1, .var i => match named path i with
    | some v => hashPlus known path n v
    | none => none
  | _, .lit c => (known.find? fun x => x.2 ≤ c % modulus ∧ c % modulus < x.2 + 2^64).map fun x => (x.1,.lit (c % modulus - x.2))
  | _, _ => none

/-- The keys on a way in the scheme of Solidity and Vyper, read from its end on. The last link comes first. -/
def wayKeys (path : List Fact) (asks : List W) (known : List (W × Nat)) (slotFirst : Bool) (first : Storage.Row) :
    List Storage.Link → W → Option (List W)
  | [], k => rowKeys path first k
  | (w,r)::ls, k => do
    let (args,far) ← hashPlus known path 6 k
    if args ∉ asks ∧ args ∉ known.map (·.1) then none else
    let later ← rowKeys path r far
    match w, args.items with
    | some 32, some [a,b] =>
      let front ← wayKeys path asks known slotFirst first ls (if slotFirst then a else b)
      return front ++ (if slotFirst then b else a) :: later
    | none, some [a] => return (← wayKeys path asks known slotFirst first ls a) ++ later
    | _, _ => none

def chainSpot (L : Storage.Layout) (path : List Fact) (asks : List W) (k : W) : Option Spot :=
  let known := namedWords L
  L.entries.zipIdx.findSome? fun
    | (.chain first rest,i) => (wayKeys path asks known L.slotFirst first rest.reverse k).map (⟨i,·,0⟩)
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
        rw [List.mem_singleton.mp hp,← b]; exact List.mem_append_right _ ask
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

/-- What a linear form adds up to. -/
def sumOf (σ : Val) (x : List (W × Nat)) : Nat := (x.map fun (v,k) => k * v.den σ).sum

theorem sumOf_append (x y : List (W × Nat)) : sumOf σ (x ++ y) = sumOf σ x + sumOf σ y := by
  simp only [sumOf,List.map_append,List.sum_append]

theorem sumOf_scale (x : List (W × Nat)) (t : Nat) : sumOf σ (x.map fun (v,k) => (v,k * t)) = sumOf σ x * t := by
  induction x with
  | nil => simp [sumOf]
  | cons y x ih =>
    simp only [sumOf,List.map_map,List.map_cons,List.sum_cons] at ih ⊢
    rw [Function.comp_def] at ih ⊢
    rw [ih,Nat.add_mul,Nat.mul_right_comm]

theorem linear_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) (n : Nat) (w : W) :
    ∀ {x : List (W × Nat)} {c : Nat}, linear path n w = some (x,c) → w.den σ = (sumOf σ x + c) % modulus := by
  have atom (w : W) : w.den σ = (sumOf σ [(w,1)] + 0) % modulus := by
    simp only [sumOf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.one_mul,Nat.add_zero]
    exact (Nat.mod_eq_of_lt (W.den_lt wf w)).symm
  have scaled {a : W} {x : List (W × Nat)} {c t : Nat} (h : a.den σ = (sumOf σ x + c) % modulus) :
      (a.den σ * t) % modulus = (sumOf σ (x.map fun (v,k) => (v,k * t)) + c * t) % modulus := by
    rw [sumOf_scale,h,Nat.mod_mul_mod,Nat.add_mul]
  fun_induction linear path n w <;> intro x c h
  case case1 => cases h; simp [sumOf,W.den]
  case case2 =>
    rename_i n a b x' c' y d hb ha iha ihb
    cases h
    simp only [W.den,Bin.eval]
    rw [iha ha,ihb hb,sumOf_append,Nat.add_mod_mod,Nat.mod_add_mod]
    congr 1; omega
  case case3 => cases h
  case case4 =>
    rename_i n t a iha
    obtain ⟨⟨x',c'⟩,ha,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    simp only [W.den,Bin.eval]
    rw [Nat.mul_comm]
    exact scaled (iha ha)
  case case5 =>
    rename_i n a t _ iha
    obtain ⟨⟨x',c'⟩,ha,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    simp only [W.den,Bin.eval]
    exact scaled (iha ha)
  case case6 =>
    rename_i n t a lt iha
    obtain ⟨⟨x',c'⟩,ha,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    simp only [W.den,Bin.eval,if_pos lt,Nat.shiftLeft_eq]
    exact scaled (iha ha)
  case case7 => cases h
  case case8 =>
    rename_i n i v e ih
    rw [W.den,named_den holds e]
    exact ih h
  case case9 => cases h; exact atom _
  case case10 => cases h; exact atom _

theorem pickFactor_sum {s : Nat} : ∀ {x r : List (W × Nat)} {w : W}, pickFactor s x = some (w,r) →
    sumOf σ x = s * w.den σ + sumOf σ r
  | [], _, _, h => by cases h
  | (v,t)::x, r, w, h => by
    unfold pickFactor at h
    split at h
    · next e => cases h; subst e; simp [sumOf]
    · obtain ⟨⟨v',r'⟩,e,h⟩ := Option.map_eq_some_iff.mp h
      cases h
      have := pickFactor_sum e
      simp only [sumOf,List.map_cons,List.sum_cons] at this ⊢
      omega

theorem sumOf_le (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) :
    ∀ x : List (W × Nat), sumOf σ x ≤ (x.map fun p => p.2 * p.1.top path).sum
  | [] => Nat.le_refl _
  | (w,t)::x => by
    simp only [sumOf,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (W.top_le wf holds w)) (sumOf_le wf holds x)

theorem indicesOf_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) : ∀ {ds : List Storage.Dim} {x : List (W × Nat)} {rem : Nat}
    {ks : List W}, indicesOf path ds x rem = some ks →
      Storage.Below (ks.map (W.den σ)) (ds.map (·.count)) ∧ sumOf σ x + rem = Storage.along ds (ks.map (W.den σ))
  | [], [], 0, ks, h => by cases h; exact ⟨trivial,rfl⟩
  | [], [], _+1, _, h => by cases h
  | [], _::_, _, _, h => by cases h
  | d::ds, x, rem, ks, h => by
    unfold indicesOf at h
    split at h
    · next le =>
      split at h
      · next w r e =>
        split at h
        · next lt =>
          obtain ⟨ks',h',rfl⟩ := Option.map_eq_some_iff.mp h
          have ⟨below,sum⟩ := indicesOf_den wf holds h'
          have sx := pickFactor_sum (σ := σ) e
          refine ⟨⟨Nat.lt_of_le_of_lt (W.top_le wf holds w) lt,below⟩,?_⟩
          simp only [List.map_cons,Storage.along]
          rw [Nat.mul_comm (W.den σ w)]
          omega
        · cases h
      · next e =>
        dsimp only at h
        split at h
        · next lt =>
          obtain ⟨ks',h',rfl⟩ := Option.map_eq_some_iff.mp h
          have ⟨below,sum⟩ := indicesOf_den wf holds h'
          have lit : (W.lit ((rem - d.start) / d.stride)).den σ = (rem - d.start) / d.stride := by
            rw [W.den]; exact Nat.mod_eq_of_lt lt.2
          have fits := Nat.div_mul_le_self (rem - d.start) d.stride
          refine ⟨⟨by rw [lit]; exact lt.1,below⟩,?_⟩
          simp only [List.map_cons,Storage.along,lit]
          omega
        · cases h
    · cases h

private theorem sumOf_addFactor (w : W) (k : Nat) : ∀ xs,
    sumOf σ (addFactor w k xs) = k * w.den σ + sumOf σ xs
  | [] => by simp [addFactor, sumOf]
  | (v,j)::xs => by
    have ih := sumOf_addFactor w k xs
    by_cases h : w = v
    · subst v
      simp [addFactor, sumOf, Nat.add_mul, Nat.add_assoc]
    · simp only [addFactor, if_neg h, sumOf, List.map_cons, List.sum_cons] at *
      omega

private theorem sumOf_grouped : ∀ xs, sumOf σ (groupedFactors xs) = sumOf σ xs
  | [] => rfl
  | (w,k)::xs => by
    unfold groupedFactors
    split
    · next h => rw [sumOf_grouped, h]; simp [sumOf]
    · rw [sumOf_addFactor, sumOf_grouped]; simp [sumOf]

private theorem matchRow_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ)
    {ds : List Storage.Dim} {xs : List (W × Nat)} {rem : Nat} {ks : List W}
    (h : matchRow path ds xs rem = some ks) :
    Storage.Below (ks.map (W.den σ)) (ds.map (·.count)) ∧ sumOf σ xs + rem = Storage.along ds (ks.map (W.den σ)) := by
  unfold matchRow at h
  split at h
  · next eq => cases h; exact indicesOf_den wf holds eq
  · rw [← sumOf_grouped (σ := σ) xs]
    exact indicesOf_den wf holds h

theorem rowKeys_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) {r : Storage.Row} {k : W} {ks : List W}
    (h : rowKeys path r k = some ks) : Storage.Below (ks.map (W.den σ)) (r.dims.map (·.count)) ∧ k.den σ = r.far (ks.map (W.den σ)) := by
  unfold rowKeys at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨x,c⟩,e,h⟩ := h
  dsimp only at h
  split at h
  · next ok =>
    have ⟨below,sum⟩ := matchRow_den wf holds h
    have val := linear_den wf holds _ _ e
    have le := sumOf_le wf holds x
    refine ⟨below,?_⟩
    rw [val,Nat.mod_eq_of_lt (by omega),Storage.Row.far]
    omega
  · cases h

theorem W.bytes_ofWords (ρ : Val) : ∀ ws : List Nat, (W.ofWords ws).bytes ρ = ws.flatMap fun w => write 32 (w % modulus)
  | [] => rfl
  | w :: ws => by simp only [W.ofWords,W.bytes,W.den,List.flatMap_cons,W.bytes_ofWords ρ ws]

theorem namedWords_sound {L : Storage.Layout} {x : W × Nat} (m : x ∈ namedWords L) :
    ∃ b ∈ L.named, x.1.bytes σ = b ∧ x.2 = EVM.keccak b := by
  obtain ⟨b,mb,e⟩ := List.mem_filterMap.mp m
  dsimp only at e
  split at e
  · next same => cases e; exact ⟨b,mb,by rw [W.bytes_ofWords]; exact same,rfl⟩
  · cases e

theorem hashPlus_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) {known : List (W × Nat)}
    (agree : ∀ x ∈ known, H.word (x.1.bytes σ) = x.2) (n : Nat) (k : W) : ∀ {args far : W},
    hashPlus known path n k = some (args,far) → k.den σ = (H.word (args.bytes σ) + far.den σ) % modulus := by
  fun_induction hashPlus known path n k <;> intro args far h
  case case1 => cases h; rw [W.den,W.den,Nat.zero_mod,Nat.add_zero,Nat.mod_eq_of_lt (H.lt _)]
  case case2 =>
    rename_i n a b args' f e ih
    cases h
    simp only [W.den,Bin.eval]
    rw [ih e,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  case case3 =>
    rename_i n a b no ih2 ih1
    obtain ⟨⟨args',f⟩,e,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    simp only [W.den,Bin.eval]
    first | rw [ih1 e] | rw [ih2 e]
    rw [Nat.add_mod_mod,Nat.add_mod_mod,Nat.add_left_comm]
  case case4 =>
    rename_i n i v e ih
    rw [W.den,named_den holds e]
    exact ih h
  case case6 =>
    rename_i c
    obtain ⟨x,found,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    have ok := List.find?_some found
    simp only [decide_eq_true_eq] at ok
    have lo := ok.1
    rw [W.den,W.den,agree x (List.mem_of_find?_eq_some found),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by decide))),Nat.add_sub_cancel' lo,Nat.mod_mod]
  all_goals cases h

/-- What the keys on a way say. -/
theorem wayKeys_den (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) (asked : ∀ a ∈ asks, a.bytes σ ∈ σ.asked)
    {known : List (W × Nat)} {names : List EVM.Bytes} (agree : ∀ x ∈ known, x.1.bytes σ ∈ names ∧ H.word (x.1.bytes σ) = x.2)
    {f : Bool} {first : Storage.Row} : ∀ {ls : List Storage.Link} {k : W} {ks : List W},
      wayKeys path asks known f first ls k = some ks →
      Storage.Below (ks.map (W.den σ)) (first.dims.map (·.count) ++ Storage.limits ls.reverse) ∧
      Storage.arrive f (first.far (ks.map (W.den σ))) (Storage.links ls.reverse ((ks.map (W.den σ)).drop first.dims.length)) = k.den σ ∧
      ∀ p ∈ Storage.hashes f (first.far (ks.map (W.den σ))) (Storage.links ls.reverse ((ks.map (W.den σ)).drop first.dims.length)),
        p ∈ names ++ σ.asked := by
  intro ls
  induction ls with
  | nil =>
    intro k ks h
    have ⟨a,b⟩ := rowKeys_den wf holds (h : rowKeys path first k = some ks)
    refine ⟨by rw [List.reverse_nil]; simp only [Storage.limits,List.append_nil]; exact a,?_,nofun⟩
    rw [List.reverse_nil,Storage.links,Storage.arrive,b]
  | cons l ls ih =>
    intro k ks h
    obtain ⟨w,r⟩ := l
    simp only [wayKeys,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨args,far⟩,split_,h⟩ := h
    have slot := hashPlus_den wf holds (fun x m => (agree x m).2) _ _ split_
    dsimp only at h
    split at h
    · cases h
    next mem =>
    have hashed : args.bytes σ ∈ names ++ σ.asked := by
      by_cases a : args ∈ asks
      · exact List.mem_append_right _ (asked _ a)
      · obtain ⟨x,mx,e⟩ := List.mem_map.mp (Classical.byContradiction fun b => mem ⟨a,b⟩)
        rw [← e]; exact List.mem_append_left _ (agree x mx).1
    obtain ⟨later,row,h⟩ := Option.bind_eq_some_iff.mp h
    have ⟨low_r,far_eq⟩ := rowKeys_den wf holds row
    -- one link more at the end
    have more {here : W} {front own : List W} {key : EVM.Bytes} (e : wayKeys path asks known f first ls here = some front)
        (low : Storage.Below (own.map (W.den σ)) (Storage.limits [(w,r)]))
        (link : Storage.links [(w,r)] (own.map (W.den σ)) = [(key,far.den σ)])
        (bytes : args.bytes σ = Storage.joined f (here.den σ) key) :
        Storage.Below ((front ++ own).map (W.den σ)) (first.dims.map (·.count) ++ Storage.limits ((w,r)::ls).reverse) ∧
        Storage.arrive f (first.far ((front ++ own).map (W.den σ)))
          (Storage.links ((w,r)::ls).reverse (((front ++ own).map (W.den σ)).drop first.dims.length)) = k.den σ ∧
        ∀ p ∈ Storage.hashes f (first.far ((front ++ own).map (W.den σ)))
          (Storage.links ((w,r)::ls).reverse (((front ++ own).map (W.den σ)).drop first.dims.length)), p ∈ names ++ σ.asked := by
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
      · exact slot.symm
      · rcases List.mem_append.mp mp with mp | mp
        · exact c p mp
        · rw [List.mem_singleton.mp mp]; exact hashed
    split at h
    · next a b items _ =>
      obtain ⟨front,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      refine more (key := write 32 ((if f then b else a).den σ)) e ?_ ?_ ?_
      · simp only [Storage.limits,List.append_nil,List.map_cons]; exact ⟨W.den_lt wf _,low_r⟩
      · simp only [Storage.links,List.map_cons,List.headD_cons,List.drop_succ_cons,List.drop_zero,far_eq]
      · rw [items_den items]
        unfold Storage.joined
        cases f <;> simp
    · next a items _ =>
      obtain ⟨front,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      refine more (key := []) e ?_ ?_ ?_
      · simp only [Storage.limits,List.append_nil]; exact low_r
      · simp only [Storage.links,far_eq]
      · rw [items_den items]
        unfold Storage.joined
        cases f <;> simp
    · cases h

theorem chainSpot_is (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ) (asked : ∀ a ∈ asks, a.bytes σ ∈ σ.asked)
    (agree : ∀ b ∈ L.named, H.word b = EVM.keccak b) {k : W} {c : Spot}
    (h : chainSpot L path asks k = some c) : c.Is L σ k := by
  obtain ⟨⟨e,i⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some h
  have at_ := List.mem_zipIdx_iff_getElem?.mp mem
  split at hit
  · next first rest i eq' =>
    cases eq'
    obtain ⟨ks,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
    have ⟨a,b,c⟩ := wayKeys_den wf holds asked (names := L.named) (fun x m => by
      obtain ⟨b,mb,e,k⟩ := namedWords_sound (σ := σ) m
      rw [e,k]; exact ⟨mb,agree b mb⟩) ok
    rw [List.reverse_reverse] at a b c
    refine ⟨?_,⟨_,at_,a,rfl⟩,?_⟩
    · simp only [Storage.Layout.slot,Spot.cell]
      rw [at_]; exact b
    · intro p hp
      simp only [Storage.Layout.preimages,Spot.cell] at hp
      rw [at_] at hp; exact c p hp
  · contradiction

theorem spotOf_is (wf : σ.WF) (holds : ∀ f ∈ path, f.holds σ)
    (asked : ∀ a ∈ asks, a.bytes σ ∈ σ.asked) (agree : ∀ b ∈ L.named, H.word b = EVM.keccak b) {k : W} {c : Spot}
    (h : spotOf L path asks k = some c) : c.Is L σ k := by
  unfold spotOf at h
  split at h
  · next args f e =>
    split at h
    · next m => exact hashSpot_is wf holds (asked _ m) h (slotHash_den e)
    · contradiction
  · split at h
    · next low => cases h; exact lowSpot_is wf holds low
    · exact chainSpot_is wf holds asked agree h

end Hence.Core.Exec
