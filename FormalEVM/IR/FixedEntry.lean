import FormalEVM.IR.GatedBucket
import FormalEVM.World.Reject
import FormalEVM.DSL.Fixed.Core
import FormalEVM.EVM.Keccak

/-! Fixed-width ABI products with an optional shared transient gate. The table checks
    canonical signatures AND the wire width of each product. Value and length
    are checked before decoding addresses, bools and signed indices. -/
namespace FormalEVM.IR.FixedEntry
open EVM DSL.Fixed World.Execution
set_option maxHeartbeats 900000

def tag (h : Header) := methodID h.canonical
def shape (h : Header) := (tag h,h.size)
abbrev Row := Bucket.Method × Nat
def wire (r : Row) := (r.1.tag,r.2)

/-- A packed jump has already checked the full selector, value and length.
    The wire width must agree with that checked at its unique destination. -/
def gate (guarded : Bool) (c : Bytes) (plan : Bucket.Plan) (m : Bucket.Method) (size : Nat) :=
  if guarded then Bucket.gate c m.pc size (GatedBucket.rejectPC plan)
  else if Packed.active plan then decide (Packed.argSize plan (m.tag % Packed.divisor plan) = size)
  else Bucket.gate c m.pc size (GatedBucket.rejectPC plan false)

/-- Omitting the gate verifies only the selector and ABI path. This is
    insufficient for callbacks into a busy contract. The default and all
    consumers of the gate installation proof require the gate. -/
structure Checked (c : Bytes) (plan : Bucket.Plan) (headers : List Header) (rows : List Row) (guarded : Bool := true) : Prop where
  router : GatedBucket.check c plan true guarded = true
  closed : plan.fallback = none
  layout : rows.map Prod.fst = plan.methods
  covers : (headers.map shape).Perm (rows.map wire)
  gates : rows.all (fun r => FixedEntry.gate guarded c plan r.1 r.2) = true

variable {guarded : Bool} {c : Bytes} {plan : Bucket.Plan} {hs : List Header} {rows : List Row}
    {h : Header} {i : Input} {j : State} {f : World.Frame}

theorem Checked.binding (ok : Checked c plan hs rows guarded) (mem : h ∈ hs) :
    ∃ m ∈ plan.methods, tag h = m.tag ∧
      FixedEntry.gate guarded c plan m h.size = true := by
  have eq := ok.covers.mem_iff.mp (List.mem_map_of_mem (f := shape) mem)
  obtain ⟨⟨m,n⟩,member,e⟩ := List.mem_map.mp eq
  have q : m.tag = tag h ∧ n = h.size := Prod.mk.inj e
  obtain ⟨same,rfl⟩ := q
  exact ⟨m,ok.layout ▸ List.mem_map_of_mem (f := Prod.fst) member,same.symm,
    List.all_eq_true.mp ok.gates _ member⟩

theorem Checked.tags (ok : Checked c plan hs rows guarded) :
    (hs.map tag).Perm (plan.methods.map Bucket.Method.tag) := by
  have h := ok.covers.map Prod.fst
  rw [← ok.layout,List.map_map]
  rw [List.map_map,List.map_map] at h
  exact h

theorem Checked.distinct (ok : Checked c plan hs rows guarded) : (hs.map tag).Nodup :=
  ok.tags.nodup_iff.mpr (GatedBucket.distinct ok.router).1

theorem Checked.absent (ok : Checked c plan hs rows guarded) :
    Bucket.select plan i = none ↔ ∀ d ∈ hs, Region.sig i ≠ tag d := by
  rw [GatedBucket.absent_iff]
  constructor
  · intro miss d member
    obtain ⟨m,entry,e,_⟩ := ok.binding member
    exact fun hit => miss m entry (hit.trans e)
  · intro miss m entry
    have a := ok.tags.mem_iff.mpr (List.mem_map_of_mem (f := Bucket.Method.tag) entry)
    obtain ⟨d,member,e⟩ := List.mem_map.mp a
    exact fun hit => miss d member (hit.trans e.symm)

theorem Checked.unknown (ok : Checked c plan hs rows guarded)
    (code : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (miss : ∀ d ∈ hs, Region.sig (World.Pure.input f) ≠ tag d) :
    run j f = if f.gas < GatedBucket.fee plan f guarded + 5 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - (GatedBucket.fee plan f guarded + 5),[]⟩ :=
  GatedBucket.denied ok.router code native free (ok.absent.mpr miss) (.inr ok.closed)

/-- A standalone short-input prologue rejects with the selector still on
    the stack. A merged ABI gate pops it even for a truncated request. -/
def remaining (p : Bucket.Plan) (i : Input) : List Nat :=
  if 4 ≤ i.data.length ∨ GatedBucket.merged p (Region.sig i) then [] else [Region.sig i]

def extra (p : Bucket.Plan) (t : Nat) :=
  if GatedBucket.merged p t then 0 else if t % 256 = 0 then 22 else 0

/-- Keep selector arithmetic on open calldata out of definitional equality
    while composing gas-parametric paths. The checked projection below
    exposes the exact amount for both short and full calldata. -/
private opaque amount (k : Nat) : {v : Nat // v = k} := ⟨k, rfl⟩

def charge (p : Bucket.Plan) (n : Nat) (i : Input) :=
  (amount (GatedBucket.cost p i + extra p (Region.sig i) +
    if 4 ≤ i.data.length ∨ GatedBucket.merged p (Region.sig i) then Bucket.gateCost n else 0)).val

theorem charge_eq (p : Bucket.Plan) (n : Nat) (i : Input) :
    charge p n i = GatedBucket.cost p i + extra p (Region.sig i) +
    if 4 ≤ i.data.length ∨ GatedBucket.merged p (Region.sig i) then Bucket.gateCost n else 0 :=
  (amount _).property

def fee (p : Bucket.Plan) (f : World.Frame) (h : Header) (guarded : Bool := true) :=
  GatedBucket.gateFee guarded + charge p h.size (World.Pure.input f)

/-- Replay the optional prefix from its actual jump destination. -/
private theorem prologue {m : Bucket.Method} (ok : Checked c plan hs rows guarded)
    (mem : m ∈ plan.methods) (hit : Region.sig i = m.tag) (plain : GatedBucket.merged plan m.tag = false) :
    Path c i ⟨GatedLinear.landing m,[m.tag],[]⟩ (if Region.sig i % 256 = 0 then 22 else 0)
      ⟨if 4 ≤ i.data.length then m.pc else GatedBucket.rejectPC plan guarded,[m.tag],[]⟩ := by
  by_cases last : m.tag % 256 = 0
  · have raw := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ok.router).1).2 m mem
    simp only [last,↓reduceIte,plain,Bool.false_eq_true,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at raw
    obtain ⟨_,width,a,⟨b,v⟩,d,e,⟨f,w⟩,g,_⟩ := raw
    have dest := of_decide_eq_true (Bool.and_eq_true_iff.mp (GatedBucket.deny ok.router)).2
    have offset : GatedLinear.landing m + 8 = m.pc := by
      simp only [GatedLinear.landing,last,↓reduceIte]; omega
    simp only [hit,last,↓reduceIte]
    let base := GatedLinear.landing m
    change (c[base+1+2]?.getD 0).toNat = 0x36 at d
    change (c[base+4]?.getD 0).toNat = 0x10 at e
    refine Path.first (g:=1) (b:=⟨base+1,[m.tag],[]⟩) ?_ (by simp) ?_
    · simp only [EVM.step,a,base]
    refine Path.first (Proof.Steps.push1 b v) (by simp) ?_
    refine Path.first (g:=2) (b:=⟨base+4,[i.data.length,4,m.tag],[]⟩) ?_ (by simp) ?_
    · simp only [EVM.step,d]
    refine Path.first (g:=3) (b:=⟨base+5,[flag (i.data.length < 4),m.tag],[]⟩) ?_ (by simp) ?_
    · simp only [EVM.step,e]
    refine Path.first (Proof.Steps.push1 f w) (by simp) ?_
    refine Path.first (Proof.Steps.conditional g dest) (by simp) ?_
    simp only [flag]
    by_cases full : 4 ≤ i.data.length
    · simp only [Nat.not_lt.mpr full,full,↓reduceIte]
      have equal : base + 5 + 2 + 1 = m.pc := offset
      rw [equal]
      exact .refl _
    · simp only [Nat.lt_of_not_ge full,full,↓reduceIte,Nat.one_ne_zero]
      exact .refl _
  · have full : 4 ≤ i.data.length := Region.Compact.fullSelector (i := i) (by rw [hit]; exact last)
    simp only [hit,last,full,GatedLinear.landing,↓reduceIte]
    exact .refl _

theorem Checked.path {m : Bucket.Method} (ok : Checked c plan hs rows guarded)
    (mem : m ∈ plan.methods) (hit : Region.sig i = m.tag)
    (gate : FixedEntry.gate guarded c plan m h.size = true) :
    Path c i ⟨GatedBucket.startPC guarded,[],[]⟩ (charge plan h.size i)
      ⟨if Region.allowed h.size i then Bucket.body m.pc h.size else GatedBucket.rejectPC plan guarded,
        remaining plan i,[]⟩ := by
  have selected := (GatedBucket.selected ok.router).mpr ⟨mem,hit⟩
  cases pk : Packed.active plan
  case true =>
    obtain ⟨_,rfl,verified,enc⟩ := GatedBucket.packed ok.router pk
    simp only [FixedEntry.gate,pk,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at gate
    obtain ⟨full,got⟩ := Packed.known verified selected hit gate
    simpa only [charge_eq,remaining,extra,GatedBucket.ordinary enc,full,true_or,GatedBucket.startPC,GatedBucket.rejectPC,
      GatedBucket.cost,pk,enc,Bool.false_eq_true,↓reduceIte] using got
  have old : Bucket.gate c m.pc h.size (GatedBucket.rejectPC plan guarded) = true := by
    cases guarded <;> simpa [FixedEntry.gate,pk] using gate
  have head := GatedBucket.toLanding i ok.router pk
  simp only [GatedBucket.landingPC,selected,Option.map_some,Option.getD_some,hit] at head
  cases folded : GatedBucket.merged plan m.tag
  case true =>
    have sized : h.size ≠ 4 := by
      intro four
      have len := GatedBucket.sizedLanding ok.router mem folded
      simp [Bucket.gate,four,Region.sees,len] at old
    simp only [GatedBucket.landing,folded,↓reduceIte] at head
    simp only [charge_eq,extra,remaining,hit,folded,or_true,↓reduceIte,Nat.add_zero]
    exact head.trans (Bucket.checkedLength old (GatedBucket.deny ok.router) (fun eq => (sized eq).elim))
  simp only [GatedBucket.landing,folded,Bool.false_eq_true,↓reduceIte] at head
  have pre := head.trans (prologue ok mem hit folded)
  simp only [charge_eq,extra,remaining,hit,folded,Bool.false_eq_true,or_false,↓reduceIte] at pre ⊢
  by_cases full : 4 ≤ i.data.length
  · simp only [full,↓reduceIte] at pre ⊢
    exact pre.trans (Bucket.guarded old (GatedBucket.deny ok.router) full)
  · have bad : ¬Region.allowed h.size i :=
      fun a => full (Nat.le_trans (Nat.le_add_right _ _) a.2)
    simpa only [full,bad,↓reduceIte,Nat.add_zero] using pre

theorem Checked.allowedPath {m : Bucket.Method} (ok : Checked c plan hs rows guarded)
    (mem : m ∈ plan.methods) (hit : Region.sig i = m.tag)
    (gate : FixedEntry.gate guarded c plan m h.size = true)
    (allow : Region.allowed h.size i) :
    Path c i ⟨GatedBucket.startPC guarded,[],[]⟩ (charge plan h.size i) ⟨Bucket.body m.pc h.size,[],[]⟩ := by
  have full : 4 ≤ i.data.length := Nat.le_trans (Nat.le_add_right _ _) allow.2
  simpa only [allow,remaining,full,true_or,↓reduceIte] using ok.path (h := h) mem hit gate

theorem Checked.enter (ok : Checked c plan hs rows guarded)
    (code : j.ledger.code f.codeAt = c) (free : j.ledger.state.transient f.owner 0 = 0)
    (mem : h ∈ hs) (hit : Region.sig (World.Pure.input f) = tag h) :
    ∃ m ∈ plan.methods, tag h = m.tag ∧
      Gate.Linear (start j f) (fee plan f h guarded)
        (next (start j f) (fee plan f h guarded)
          ⟨if Region.allowed h.size (World.Pure.input f) then Bucket.body m.pc h.size
            else GatedBucket.rejectPC plan guarded,remaining plan (World.Pure.input f),[]⟩ j) := by
  obtain ⟨m,member,eq,guard⟩ := ok.binding mem
  have sig := hit.trans eq
  exact ⟨m,member,eq,GatedBucket.prependAt ok.router code free (ok.path (h := h) member sig guard)⟩

theorem Checked.malformed (ok : Checked c plan hs rows guarded)
    (code : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0)
    (mem : h ∈ hs) (hit : Region.sig (World.Pure.input f) = tag h)
    (bad : ¬Region.allowed h.size (World.Pure.input f)) :
    run j f = if f.gas < fee plan f h guarded + 5 then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas - (fee plan f h guarded + 5),[]⟩ := by
  obtain ⟨_,_,_,path⟩ := ok.enter code free mem hit
  simp only [bad,↓reduceIte] at path
  have deny := GatedBucket.rejection ok.router
  rw [← code] at deny
  rw [World.Execution.run,native]
  simp only [Bool.false_eq_true,↓reduceIte]
  let i := World.Pure.input f
  let q := next (start j f) (fee plan f h guarded) ⟨GatedBucket.rejectPC plan guarded,remaining plan i,[]⟩ j
  have visible : Gate.Deny (image q) (GatedBucket.rejectPC plan guarded) := by
    simp only [image,q,next,start]; exact deny
  exact Gate.Deny.linear (q := q) (s := remaining plan i) (m := []) visible path rfl
    (by unfold remaining; split <;> simp) j

end FormalEVM.IR.FixedEntry
