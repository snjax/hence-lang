import FormalEVM.IR.ServiceSelector
import FormalEVM.IR.BucketResult

namespace FormalEVM.IR.ServiceRoute
open EVM DSL.Service

/-- The backend may reorder the methods. It must prove that its complete
    selector multiset agrees with the program, including inherited methods. -/
def Covers (p : Program) (q : Bucket.Plan) : Prop :=
  (p.endpoints.map tag).Perm (q.methods.map Bucket.Method.tag)

variable {p : Program} {c : Bytes} {q : Bucket.Plan} {i : Input} {e : Endpoint}
  {m : Bucket.Method} {args : List Nat}

theorem Covers.distinct (link : Covers p q) (checked : Bucket.check c q = true) :
    (p.endpoints.map tag).Nodup :=
  List.Perm.nodup_iff link |>.mpr (Bucket.distinct checked).1

theorem Covers.entry (link : Covers p q) (member : e ∈ p.endpoints) :
    ∃ m ∈ q.methods, m.tag = tag e :=
  List.mem_map.mp ((List.Perm.mem_iff link).mp (List.mem_map_of_mem member))

theorem Covers.endpoint (link : Covers p q) (member : m ∈ q.methods) :
    ∃ e ∈ p.endpoints, tag e = m.tag :=
  List.mem_map.mp ((List.Perm.mem_iff link).mpr (List.mem_map_of_mem member))

/-- A tag hit alone cannot admit a call with malformed calldata. -/
theorem selected_iff (checked : Bucket.check c q = true) (link : Covers p q)
    (valid : p.valid = true) (member : e ∈ p.endpoints) :
    route p i = (.named e.name,args) ↔
      (∃ m, Bucket.select q i = some m ∧ m.tag = tag e) ∧
        decode e.types ((i.data.drop 4).map UInt8.toNat) = some args := by
  rw [named_iff valid (link.distinct checked) member]
  constructor
  · rintro ⟨_,hit,decoded⟩
    obtain ⟨m,mem,eq⟩ := link.entry member
    exact ⟨⟨m,(Bucket.selected checked).mpr ⟨mem,hit.trans eq.symm⟩,eq⟩,decoded⟩
  · rintro ⟨⟨m,h,tagEq⟩,decoded⟩
    exact ⟨Bucket.longEnough checked h,((Bucket.selected checked).mp h).2.trans tagEq,decoded⟩

theorem enter (checked : Bucket.check c q = true) (link : Covers p q)
    (valid : p.valid = true) (member : e ∈ p.endpoints)
    (named : route p i = (.named e.name,args)) :
    ∃ m ∈ q.methods, m.tag = tag e ∧ Path c i {} (Bucket.cost q i) ⟨m.pc,[m.tag],[]⟩ := by
  obtain ⟨⟨m,chosen,eq⟩,_⟩ := (selected_iff checked link valid member).mp named
  obtain ⟨mem,hit⟩ := (Bucket.selected checked).mp chosen
  exact ⟨m,mem,eq,Bucket.enter checked mem hit⟩

/-- Both unknown selectors and nonempty short calldata take the reject arm,
    even if this table also has a receive arm. -/
theorem miss (checked : Bucket.check c q = true) (link : Covers p q)
    (none : Bucket.select q i = Option.none) (nonempty : i.data ≠ []) :
    route p i = (.invalid,[]) ∧
    Path c i {} (Bucket.cost q i) ⟨Bucket.rejectPC q,[Region.sig i],[]⟩ := by
  refine ⟨?_,Bucket.refused checked none (.inl (by simpa using nonempty))⟩
  by_cases long : 4 ≤ i.data.length
  · apply Program.miss (by simpa using nonempty)
    intro ep mem eq
    obtain ⟨m,registered,agree⟩ := link.entry mem
    rw [word_read long] at eq
    exact Bucket.absent_iff.mp none m registered (eq.symm.trans agree.symm)
  · exact short nonempty (Nat.lt_of_not_le long)

/-- A selected arm is invalid precisely when its arguments cannot be decoded. -/
theorem malformed_iff (checked : Bucket.check c q = true) (link : Covers p q)
    (member : e ∈ p.endpoints) (picked : Bucket.select q i = some m) (same : m.tag = tag e) :
    route p i = (.invalid,[]) ↔ decode e.types ((i.data.drop 4).map UInt8.toNat) = none := by
  have sig := ((Bucket.selected checked).mp picked).2.trans same
  rw [resolve (link.distinct checked) member (Bucket.longEnough checked picked) sig]
  cases decode e.types ((i.data.drop 4).map UInt8.toNat) <;> simp

/-- Complete case split for the invalid outcome, including a hit with dirty
    arguments and an enabled receive arm. -/
theorem invalid_iff (checked : Bucket.check c q = true) (link : Covers p q) :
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
      obtain ⟨e,mem,eq⟩ := link.endpoint ((Bucket.selected checked).mp selected).1
      exact Or.inr ⟨m,rfl,e,mem,eq.symm,(malformed_iff checked link mem selected eq.symm).mp bad⟩
  · rintro (⟨nonempty,unknown⟩ | ⟨m,selected,e,mem,eq,bad⟩)
    · exact (miss checked link unknown nonempty).1
    · exact (malformed_iff checked link mem selected eq).mpr bad

/-- A table with an enabled receiver takes that arm exactly for empty calldata. -/
theorem receive {pc : Nat} (checked : Bucket.check c q = true)
    (enabled : q.fallback = some pc) (data : (route p i).1 = .empty) :
    Path c i {} (Bucket.cost q i) ⟨pc,[Region.sig i],[]⟩ := by
  exact Bucket.empty checked enabled (by simp [empty_iff.mp data])

end FormalEVM.IR.ServiceRoute
