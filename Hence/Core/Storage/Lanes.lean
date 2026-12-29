import Hence.Core.Exec.Parts
import Hence.Core.Theory.Group

/-! Bit fields chosen independently for each key of a small table. The search has no
    authority. `Lanes.check` tests a proposal against the actual specification and
    the existing physical layout. This module does not change Package.housed. -/
namespace Hence.Core.Storage

/-- A single logical coordinate occupies the bits [shift, shift + width) of slot. -/
structure Lane where
  table : String
  keys : List Nat
  slot : Nat
  shift : Nat
  width : Nat
  deriving DecidableEq, Repr

namespace Lane

def read (x : Lane) (w : Nat) := (w >>> x.shift) % 2^x.width

def write (x : Lane) (w v : Nat) :=
  w ^^^ ((w ^^^ (v <<< x.shift)) &&& ((2^x.width - 1) <<< x.shift))

theorem bit (x : Lane) (w v i : Nat) :
    (x.write w v).testBit i = if x.shift ≤ i ∧ i < x.shift + x.width
      then v.testBit (i-x.shift) else w.testBit i := by
  simp only [write,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases lo : i ≥ x.shift
  · by_cases hi : i - x.shift < x.width
    · simp [lo,hi,show x.shift ≤ i ∧ i < x.shift + x.width by omega]
    · simp [lo,hi,show ¬i < x.shift + x.width by omega]
  · simp [lo]

theorem read_write (x : Lane) (w v : Nat) : x.read (x.write w v) = v % 2^x.width := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [read,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,bit]
  by_cases hi : i < x.width <;> simp [hi]

def apart (x y : Lane) : Bool :=
  x.slot != y.slot || x.shift + x.width ≤ y.shift || y.shift + y.width ≤ x.shift

theorem frame {x y : Lane} (safe : x.apart y = true) (w v : Nat) :
    y.read (if x.slot = y.slot then x.write w v else w) = y.read w := by
  split
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [apart,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at safe
    simp only [read,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,bit]
    by_cases hi : i < y.width
    · rw [ite_eq_right (by omega)]
    · simp [hi]
  · rfl

theorem write_lt (x : Lane) {w : Nat} (word : w < 2^256) (endBit : x.shift + x.width ≤ 256) (v : Nat) :
    x.write w v < 2^256 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [bit,ite_eq_right (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le word (Nat.pow_le_pow_right (by decide) hi))

def key (x : Lane) := (x.table,x.keys)

end Lane

namespace Lanes

/-- The ordinary type bounds and the bounds for particular keys implied by the invariants. -/
def caps (p : Spec) : List Spec.Cap :=
  (p.tables.filterMap fun t => t.value.bound.map fun b => ⟨t.name,none,b⟩) ++
  p.invariants.flatMap (·.rule.limits (Spec.Caps.valid p))

theorem caps_true {p : Spec} {s : Spec.State} (valid : Spec.Valid p s) :
    ∀ c ∈ caps p, c.True s := by
  intro c hc
  rcases List.mem_append.mp hc with decl | rule
  · obtain ⟨t,ht,eq⟩ := List.mem_filterMap.mp decl
    cases bound : t.value.bound <;> simp [bound] at eq
    subst c
    intro ks _
    simpa [Spec.Ty.has,bound] using valid.1 t ht ks
  · obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp rule
    exact Spec.Rule.limits_true (Spec.Low.valid valid) (valid.2 i hi) c mem

def applies (x : Lane) (c : Spec.Cap) := c.table == x.table && c.contains x.keys

/-- Leave the upgrade word at the top of the first direct range untouched. -/
def fits (cs : List Spec.Cap) (x : Lane) : Bool :=
  0 < x.width && x.shift + x.width ≤ 256 && x.slot < 2^161-1 &&
    cs.any fun c => applies x c && c.limit ≤ 2^x.width

def selected (p : Spec) (names : List String) := p.tables.filter fun t => names.contains t.name

def finite (t : Spec.Table) : Bool :=
  (t.value.pieces == [.whole]) && (Spec.howMany t.keys).any fun n => 0 < n && n ≤ 64

def targets (ts : List Spec.Table) :=
  ts.flatMap fun t => (Spec.objectsOf t.keys).map fun ks => (t.name,ks)

def slots (xs : List Lane) := (xs.map Lane.slot).eraseDups

/-- Preserve existing entry indices. Only the distinct physical words are appended. -/
def extend (rest : Layout) (xs : List Lane) : Layout :=
  { rest with entries := rest.entries ++ [.scalar (slots xs)] }

/-- Validate an arbitrary proposal. The layout still has to pass the ordinary checker.
    A new fixed interval may not increase the collision risk of a foreign layout. -/
def check (p : Spec) (names : List String) (rest : Layout) (xs : List Lane) : Bool :=
  let ts := selected p names
  let cs := caps p
  let full := extend rest xs
  p.keyed && !names.isEmpty && decide names.Nodup && decide ((ts.map (·.name)).Perm names) && ts.all finite &&
    decide (xs.map Lane.key).Nodup && decide ((xs.map Lane.key).Perm (targets ts)) &&
    xs.all (fits cs) && (xs.all fun x => xs.all fun y => x == y || x.apart y) &&
    rest.check && full.check && full.risk == rest.risk

/-- Round to a power of two, down to one bit. No implicit word bound on UInt. -/
def candidate (cs : List Spec.Cap) (k : String × List Nat) : Option Lane := do
  let x : Lane := ⟨k.1,k.2,0,0,0⟩
  let bound ← ((cs.filter (applies x)).map (·.limit)).min?
  let width ← [1,2,4,8,16,32,64,128,256].find? fun n => bound ≤ 2^n
  return { x with width }

/-- First fit, widest first. The checker also accepts other choices of order and width. -/
def propose (p : Spec) (names : List String) (base : Nat) : Option (List Lane) := do
  let ts := selected p names
  guard (ts.all finite && decide ((ts.map (·.name)).Perm names))
  let cs := caps p
  let xs ← (targets ts).mapM (candidate cs)
  let mut used : Array Nat := #[]
  let mut out : List Lane := []
  for x in xs.mergeSort (fun a b => a.width ≥ b.width) do
    let i := used.findIdx (fun n => n + x.width ≤ 256)
    let shift := used[i]?.getD 0
    used := if i == used.size then used.push x.width else used.set! i (shift + x.width)
    out := { x with slot := base + i, shift } :: out
  return out.reverse

def plan (p : Spec) (names : List String) (rest : Layout) (base : Nat) : Option (List Lane) := do
  let xs ← propose p names base
  guard (check p names rest xs)
  return xs

variable {p : Spec} {names : List String} {rest : Layout} {xs : List Lane}

/-- The parts of an accepted proposal needed by the decoder and by the storage proof. -/
structure Checked (p : Spec) (names : List String) (rest : Layout) (xs : List Lane) : Prop where
  keyed : p.keyed = true
  tables : ((selected p names).map (·.name)).Perm names
  small : ∀ t ∈ selected p names, finite t = true
  unique : (xs.map Lane.key).Nodup
  covers : (xs.map Lane.key).Perm (targets (selected p names))
  fit : ∀ x ∈ xs, fits (caps p) x = true
  separate : ∀ x ∈ xs, ∀ y ∈ xs, x = y ∨ x.apart y = true
  layout : (extend rest xs).WellFormed
  risk : (extend rest xs).risk = rest.risk

theorem checked (h : check p names rest xs = true) : Checked p names rest xs := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc] at h
  obtain ⟨keyed,_,_,tables,small,unique,covers,fit,sep,_,layout,risk⟩ := h
  exact ⟨keyed,tables,small,unique,covers,fit,sep,layout,risk⟩

theorem planned (h : plan p names rest base = some xs) : Checked p names rest xs := by
  simp only [plan,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨ys,_,ok⟩ := h
  by_cases accepted : check p names rest ys = true
  · simp [accepted,guard] at ok
    subst ys
    exact checked accepted
  · simp [accepted,guard] at ok

theorem Checked.cover (h : Checked p names rest xs) {t : Spec.Table} (mem : t ∈ p.tables)
    (named : t.name ∈ names) {ks : List Nat} (keys : Spec.keysFit t.keys ks) :
    ∃ x ∈ xs, x.key = (t.name,ks) := by
  have sel : t ∈ selected p names := List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr named⟩
  have size := h.small t sel
  simp only [finite,Bool.and_eq_true,Option.any_eq_true] at size
  obtain ⟨_,count,_⟩ := size.2
  exact List.mem_map.mp (h.covers.mem_iff.mpr (List.mem_flatMap.mpr
    ⟨t,sel,List.mem_map.mpr ⟨ks,Spec.mem_objectsOf count keys,rfl⟩⟩))

theorem Checked.bound (h : Checked p names rest xs) {x : Lane} (m : x ∈ xs)
    {s : Spec.State} (v : Spec.Valid p s) : s x.table x.keys < 2^x.width := by
  have good := h.fit x m
  simp only [fits,applies,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,decide_eq_true_eq] at good
  obtain ⟨c,hc,⟨name,inside⟩,lim⟩ := good.2
  rw [← name]
  exact Nat.lt_of_lt_of_le (caps_true v c hc x.keys inside) lim

/-- For any valid target state, an update to one coordinate fits an EVM word, reads
    back exactly and preserves every other coordinate, even in the same word. -/
theorem Checked.update (h : Checked p names rest xs) {x : Lane} (m : x ∈ xs)
    {s : Spec.State} (v : Spec.Valid p s) {w : Nat} (word : w < 2^256) :
    let u := x.write w (s x.table x.keys)
    u < 2^256 ∧ x.read u = s x.table x.keys ∧
      ∀ y ∈ xs, y.key ≠ x.key → ∀ z, y.read (if x.slot = y.slot then u else z) =
        y.read (if x.slot = y.slot then w else z) := by
  have fit := h.fit x m
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  refine ⟨x.write_lt word fit.1.1.2 _, (x.read_write ..).trans (Nat.mod_eq_of_lt (h.bound m v)), ?_⟩
  intro y my ne z
  have sep := (h.separate x m y my).resolve_left (fun e => ne (congrArg Lane.key e.symm))
  by_cases eq : x.slot = y.slot
  · simpa [eq] using Lane.frame sep w (s x.table x.keys)
  · simp [eq]

/-- A checked extension cannot write to any existing cell. Only the collision
    premise of the original layout occurs, even when that layout hashes keys. -/
theorem Checked.outside [H : EVM.Hash] (h : Checked p names rest xs) {x : Lane} (m : x ∈ xs)
    {asked : List EVM.Bytes} (safe : ¬Collides H rest.risk asked) : rest.Outside asked x.slot := by
  intro c hc ac eq
  obtain ⟨e,entry,adm⟩ := hc
  have lt := (List.getElem?_eq_some_iff.mp entry).choose
  have same : (extend rest xs).entries[c.entry]? = some e :=
    (List.getElem?_append_left lt).trans entry
  have sm : x.slot ∈ slots xs := List.mem_eraseDups.mpr (List.mem_map_of_mem m)
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp sm
  let d : Cell := ⟨rest.entries.length,[],i⟩
  have last : (extend rest xs).entries[d.entry]? = some (.scalar (slots xs)) := by
    simp [extend,d]
  have vd : (extend rest xs).Valid d :=
    ⟨_,last,rfl,(List.getElem?_eq_some_iff.mp hi).choose⟩
  have old : (extend rest xs).Asked asked c := by
    simpa [Layout.Asked,Layout.preimages,entry,same,show (extend rest xs).tagBytes = rest.tagBytes from rfl,
      show (extend rest xs).slotFirst = rest.slotFirst from rfl,show (extend rest xs).named = rest.named from rfl] using ac
  have new : (extend rest xs).Asked asked d := by simp [Layout.Asked,Layout.preimages,last]
  have eq' : (extend rest xs).slot c = (extend rest xs).slot d := by
    simpa [Layout.slot,entry,same,last,show d.field = i from rfl,hi,show (extend rest xs).tagBytes = rest.tagBytes from rfl,
      show (extend rest xs).slotFirst = rest.slotFirst from rfl] using eq
  rw [← h.risk] at safe
  have clash := Layout.slot_inj h.layout safe (c := c) ⟨_,same,adm⟩ vd old new eq'
  exact (Nat.ne_of_lt lt) (congrArg Cell.entry clash)

/-- Fill a physical word starting with zero. Unused bits are never free state. -/
def encode (s : Spec.State) (slot : Nat) : List Lane → Nat
  | [] => 0
  | x :: tail =>
    let w := encode s slot tail
    if x.slot = slot then x.write w (s x.table x.keys) else w

/-- Exactly the selected table values are visible through reads of the physical
    storage. In particular, a write cannot hide information in unused bits. -/
def Holds (xs : List Lane) (s : Spec.State) (words : Nat → Nat) : Prop :=
  ∀ i ∈ slots xs, words i = encode s i xs

theorem Checked.word (h : Checked p names rest xs) (s : Spec.State) (slot : Nat) :
    encode s slot xs < 2^256 := by
  suffices ∀ ys : List Lane, ys ⊆ xs → encode s slot ys < 2^256 from this xs (by simp)
  intro ys
  induction ys with
  | nil => exact fun _ => Nat.two_pow_pos _
  | cons x ys ih =>
    intro sub
    have good := h.fit x (sub List.mem_cons_self)
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at good
    have small := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    simp only [encode]
    split
    · exact x.write_lt small good.1.1.2 _
    · exact small

theorem Checked.read (h : Checked p names rest xs) {s : Spec.State} (v : Spec.Valid p s)
    {x : Lane} (m : x ∈ xs) : x.read (encode s x.slot xs) = s x.table x.keys := by
  suffices ∀ ys : List Lane, ys ⊆ xs → x ∈ ys → x.read (encode s x.slot ys) = s x.table x.keys from
    this xs (by simp) m
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    intro sub mem
    simp only [encode]
    rcases h.separate y (sub List.mem_cons_self) x m with rfl | sep
    · simp [Lane.read_write,Nat.mod_eq_of_lt (h.bound m v)]
    · rw [Lane.frame sep]
      exact ih (fun _ k => sub (List.mem_cons_of_mem _ k)) ((List.mem_cons.mp mem).resolve_left
        fun eq => by subst y; have fit := h.fit x m; simp [fits] at fit; simp [Lane.apart] at sep; omega)

/-- Two valid states with the same words agree on all keys of the requested tables. -/
theorem Checked.same (h : Checked p names rest xs) {s u : Spec.State} (vs : Spec.Valid p s)
    (vu : Spec.Valid p u) (eq : ∀ i ∈ slots xs, encode s i xs = encode u i xs)
    {t : Spec.Table} (mem : t ∈ p.tables) (named : t.name ∈ names) {ks : List Nat} (keys : Spec.keysFit t.keys ks) :
    s t.name ks = u t.name ks := by
  obtain ⟨x,m,k⟩ := h.cover mem named keys
  have same := (h.read vs m).symm.trans ((congrArg x.read
    (eq x.slot (List.mem_eraseDups.mpr (List.mem_map_of_mem m)))).trans (h.read vu m))
  simpa [(Prod.mk.inj k).1,(Prod.mk.inj k).2] using same

/-- A store to one lane in the EVM storage model changes exactly its decoded
    coordinate. This is a statement about storage, conditional on the target
    value coming from a valid state. It does not assume a bound on the inputs. -/
theorem Checked.store (h : Checked p names rest xs) {x : Lane} (m : x ∈ xs)
    {s u : Spec.State} (v : Spec.Valid p u) {st : EVM.Storage.State} (e : EVM.Storage.Env)
    (holds : Holds xs s st.current) (vs : Spec.Valid p s) :
    let value := u x.table x.keys
    let next := st.store e x.slot (x.write (st.current x.slot) value)
    (∀ y ∈ xs, y.read (next.current y.slot) = if y.key = x.key then value else s y.table y.keys) ∧
      (∀ i, i ≠ x.slot → next.current i = st.current i) := by
  have old (y : Lane) (my : y ∈ xs) : y.read (st.current y.slot) = s y.table y.keys := by
    rw [holds _ (List.mem_eraseDups.mpr (List.mem_map_of_mem my)),h.read vs my]
  have word : st.current x.slot < 2^256 := by
    rw [holds _ (List.mem_eraseDups.mpr (List.mem_map_of_mem m))]
    exact h.word s _
  obtain ⟨_,here,frame⟩ := h.update m v word
  refine ⟨?_,fun i ne => ite_eq_right ne⟩
  intro y my
  have same : y.key = x.key → y = x := nodup_same h.unique my m
  by_cases eq : y.key = x.key
  · rw [same eq]
    simpa [EVM.Storage.State.store] using here
  · have fr := frame y my eq (st.current y.slot)
    by_cases slot : x.slot = y.slot
    · simpa [EVM.Storage.State.store,eq,slot] using
        (show _ = s y.table y.keys from fr.trans (by rw [ite_eq_left slot,slot,old y my]))
    · simpa [EVM.Storage.State.store,eq,Ne.symm slot] using old y my

/-- Emit one update per changed physical word. All fields in the word come from
    the same target state. The order does not matter for the resulting values. -/
def changes (xs : List Lane) (s u : Spec.State) :=
  (slots xs).filter fun i => encode s i xs != encode u i xs

def commit (xs : List Lane) (u : Spec.State) (e : EVM.Storage.Env) (st : EVM.Storage.State)
    (is : List Nat) : EVM.Storage.State :=
  is.foldr (fun i state => state.store e i (encode u i xs)) st

theorem commit_current (xs : List Lane) (u : Spec.State) (e : EVM.Storage.Env)
    (st : EVM.Storage.State) (is : List Nat) (i : Nat) :
    (commit xs u e st is).current i = if i ∈ is then encode u i xs else st.current i := by
  induction is with
  | nil => simp [commit]
  | cons j js ih =>
    change (if i = j then encode u j xs else (commit xs u e st js).current i) = _
    by_cases h : i = j <;> simp [h,ih]

theorem changes_once (xs : List Lane) (s u : Spec.State) : (changes xs s u).Nodup :=
  (Spec.nodup_eraseDups _).filter _

/-- The exact word representation is preserved through a batch of updates, including
    padding. No other physical slot changes, and no unchanged word is written. -/
theorem Checked.commit (h : Checked p names rest xs) {s : Spec.State} (u : Spec.State)
    {st : EVM.Storage.State} (ok : st.Valid) (e : EVM.Storage.Env) (holds : Holds xs s st.current) :
    let is := changes xs s u
    let next := Lanes.commit xs u e st is
    next.Valid ∧ Holds xs u next.current ∧
      (∀ i, i ∉ slots xs → next.current i = st.current i) ∧
      (∀ i, i ∈ is ↔ next.current i ≠ st.current i) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i lt
    rw [commit_current]
    split
    · exact h.word u i
    · exact ok i lt
  · intro i mem
    simp only [commit_current,changes,List.mem_filter,mem,true_and,bne_iff_ne,holds i mem]
    split <;> simp_all
  · intro i out
    simp [commit_current,changes,out]
  · intro i
    by_cases mem : i ∈ slots xs
    · by_cases eq : encode s i xs = encode u i xs <;> simp [commit_current,changes,mem,holds i mem,eq,Ne.symm]
    · simp [commit_current,changes,mem]

/-- Skipping the entire batch is sound for the selected tables. -/
theorem Checked.unchanged (h : Checked p names rest xs) {s u : Spec.State} (vs : Spec.Valid p s)
    (vu : Spec.Valid p u) (empty : changes xs s u = []) {t : Spec.Table} (mem : t ∈ p.tables)
    (named : t.name ∈ names) {ks : List Nat} (keys : Spec.keysFit t.keys ks) :
    s t.name ks = u t.name ks := by
  refine h.same vs vu (fun i m => ?_) mem named keys
  refine Decidable.byContradiction fun diff => ?_
  have hit : i ∈ changes xs s u := List.mem_filter.mpr ⟨m,bne_iff_ne.mpr diff⟩
  simp [empty] at hit

end Lanes
end Hence.Core.Storage
