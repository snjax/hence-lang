import FormalEVM.IR.GatedBucket
import FormalEVM.IR.ServiceBucket

/-! Service ABI resolution for the table after the transient gate.
    Only the selector is checked by this path. The service decoder must
    still validate each argument for every hit, including a dirty word. -/
namespace FormalEVM.IR.GatedService
open EVM DSL.Service ServiceRoute

variable {p : Program} {c : Bytes} {q : Bucket.Plan} {i : Input} {e : Endpoint}
  {m : Bucket.Method} {args : List Nat}

theorem distinct (checked : GatedBucket.check c q = true) (link : Covers p q) :
    (p.endpoints.map tag).Nodup :=
  List.Perm.nodup_iff link |>.mpr (GatedBucket.distinct checked).1

/-- A tag hit alone cannot admit a call with malformed calldata. -/
theorem selected_iff (checked : GatedBucket.check c q = true) (link : Covers p q)
    (valid : p.valid = true) (member : e ∈ p.endpoints) :
    route p i = (.named e.name,args) ↔
      (∃ m, Bucket.select q i = some m ∧ m.tag = tag e) ∧
        decode e.types ((i.data.drop 4).map UInt8.toNat) = some args := by
  rw [named_iff valid (distinct checked link) member]
  constructor
  · rintro ⟨_,hit,decoded⟩
    obtain ⟨m,mem,eq⟩ := link.entry member
    exact ⟨⟨m,(GatedBucket.selected checked).mpr ⟨mem,hit.trans eq.symm⟩,eq⟩,decoded⟩
  · rintro ⟨⟨m,h,tagEq⟩,decoded⟩
    exact ⟨GatedBucket.longEnough checked h,((GatedBucket.selected checked).mp h).2.trans tagEq,decoded⟩

theorem enter (checked : GatedBucket.check c q = true) (link : Covers p q)
    (valid : p.valid = true) (member : e ∈ p.endpoints)
    (named : route p i = (.named e.name,args)) :
    ∃ m ∈ q.methods, m.tag = tag e ∧ Path c i ⟨5,[],[]⟩ (GatedBucket.cost q i) ⟨m.pc,[m.tag],[]⟩ := by
  obtain ⟨⟨m,chosen,eq⟩,_⟩ := (selected_iff checked link valid member).mp named
  obtain ⟨mem,hit⟩ := (GatedBucket.selected checked).mp chosen
  exact ⟨m,mem,eq,GatedBucket.enter checked mem hit⟩

/-- Both unknown selectors and nonempty short calldata take the reject arm,
    even if this table also has a receive arm. -/
theorem miss (checked : GatedBucket.check c q = true) (link : Covers p q)
    (none : Bucket.select q i = Option.none) (nonempty : i.data ≠ []) :
    route p i = (.invalid,[]) ∧
    Path c i ⟨5,[],[]⟩ (GatedBucket.cost q i) ⟨GatedBucket.rejectPC q,[Region.sig i],[]⟩ := by
  refine ⟨?_,GatedBucket.refused checked none (.inl (by simpa using nonempty))⟩
  by_cases long : 4 ≤ i.data.length
  · apply Program.miss (by simpa using nonempty)
    intro ep mem eq
    obtain ⟨m,registered,agree⟩ := link.entry mem
    rw [word_read long] at eq
    exact Bucket.absent_iff.mp none m registered (eq.symm.trans agree.symm)
  · exact short nonempty (Nat.lt_of_not_le long)

/-- A selected arm is invalid precisely when its arguments cannot be decoded. -/
theorem malformed_iff (checked : GatedBucket.check c q = true) (link : Covers p q)
    (member : e ∈ p.endpoints) (picked : Bucket.select q i = some m) (same : m.tag = tag e) :
    route p i = (.invalid,[]) ↔ decode e.types ((i.data.drop 4).map UInt8.toNat) = none := by
  have sig := ((GatedBucket.selected checked).mp picked).2.trans same
  rw [resolve (distinct checked link) member (GatedBucket.longEnough checked picked) sig]
  cases decode e.types ((i.data.drop 4).map UInt8.toNat) <;> simp

/-- Complete case split for the invalid outcome, including a hit with dirty
    arguments and an enabled receive arm. -/
theorem invalid_iff (checked : GatedBucket.check c q = true) (link : Covers p q) :
    route p i = (.invalid,[]) ↔
      (i.data ≠ [] ∧ Bucket.select q i = none) ∨
      ∃ m, Bucket.select q i = some m ∧ ∃ e ∈ p.endpoints,
        m.tag = tag e ∧ decode e.types ((i.data.drop 4).map UInt8.toNat) = none := by
  constructor
  · intro bad
    cases selected : Bucket.select q i with
    | none =>
      refine Or.inl ⟨?_,rfl⟩
      intro emptyData
      rw [empty emptyData] at bad
      cases bad
    | some m =>
      obtain ⟨e,mem,eq⟩ := link.endpoint ((GatedBucket.selected checked).mp selected).1
      exact Or.inr ⟨m,rfl,e,mem,eq.symm,(malformed_iff checked link mem selected eq.symm).mp bad⟩
  · rintro (⟨nonempty,unknown⟩ | ⟨m,selected,e,mem,eq,bad⟩)
    · exact (miss checked link unknown nonempty).1
    · exact (malformed_iff checked link mem selected eq).mpr bad

/-- A table with an enabled receiver takes that arm exactly for empty calldata. -/
theorem receive {pc : Nat} (checked : GatedBucket.check c q = true)
    (enabled : q.fallback = some pc) (data : (route p i).1 = .empty) :
    Path c i ⟨5,[],[]⟩ (GatedBucket.cost q i) ⟨pc,[Region.sig i],[]⟩ := by
  exact GatedBucket.empty checked enabled (by simp [empty_iff.mp data])

/-- The three possible destinations of a service that has a receive arm.
    A hit with dirty arguments reaches its method's ABI checks and must
    still be rejected there. No such hit is classified as a selector miss. -/
inductive Decision (p : Program) (q : Bucket.Plan) (i : Input) (pc : Nat) : Prop
  | receive (arm : q.fallback = some pc) (zero : i.data = [])
      (spec : route p i = (.empty,[]))
  | reject (dest : pc = GatedBucket.rejectPC q) (nonempty : i.data ≠ [])
      (unknown : Bucket.select q i = none) (spec : route p i = (.invalid,[]))
  | method (m : Bucket.Method) (e : Endpoint) (dest : pc = m.pc)
      (member : e ∈ p.endpoints) (picked : Bucket.select q i = some m)
      (full : 4 ≤ i.data.length) (same : m.tag = tag e)
      (spec : route p i = match decode e.types ((i.data.drop 4).map UInt8.toNat) with
        | some args => (.named e.name,args)
        | none => (.invalid,[]))

theorem classify {pc : Nat} (checked : GatedBucket.check c q = true) (link : Covers p q)
    (enabled : q.fallback = some pc) (i : Input) :
    Decision p q i (GatedBucket.target q i) := by
  cases picked : Bucket.select q i with
  | none =>
    by_cases zero : i.data = []
    · have target : GatedBucket.target q i = pc := by
        simp only [GatedBucket.target,picked,Option.map_none,Option.getD_none,
          GatedBucket.absent,zero,List.length_nil,↓reduceIte,enabled,Option.getD_some]
      rw [target]
      exact .receive enabled zero (empty zero)
    exact .reject (by simp [GatedBucket.target,picked,GatedBucket.absent,zero])
      zero picked (miss checked link picked zero).1
  | some m =>
    obtain ⟨mem,sel⟩ := (GatedBucket.selected checked).mp picked
    obtain ⟨e,member,same⟩ := link.endpoint mem
    have full := GatedBucket.longEnough checked picked
    exact .method m e (by simp [GatedBucket.target,picked]) member picked full same.symm
      (resolve (distinct checked link) member full (sel.trans same.symm))

/-- Starting from byte zero, the reached PC agrees with the service DSL.
    The linear prefix covers both exact gas and OOG before the destination. -/
theorem opened {j : World.Execution.State} {f : World.Frame} {pc : Nat}
    (checked : GatedBucket.check c q = true) (link : Covers p q) (enabled : q.fallback = some pc)
    (code : j.ledger.code f.codeAt = c) (free : j.ledger.state.transient f.owner 0 = 0) :
    World.Execution.Gate.Linear (World.Execution.start j f) (GatedBucket.fee q f)
        (GatedBucket.ready q j f) ∧
      Decision p q (World.Pure.input f) (GatedBucket.ready q j f).cpu.pc :=
  ⟨GatedBucket.opened checked code free,classify checked link enabled _⟩

end FormalEVM.IR.GatedService
