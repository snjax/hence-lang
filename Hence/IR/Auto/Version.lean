import Hence.IR.Auto.Parameter
import Hence.IR.Auto.Batch
import Hence.IR.Auto.Transactions

namespace Hence.IR.Auto
open EVM

variable {d d' : DSL.Contract} {l l' : Layout} {s t : Storage.State}
  {raw raw' : List Nat} {init rt init' rt' : Bytes} {param param' : Bool}

theorem Parameterized.fresh {R : Prop} {entry key bits sender addr value gas access c paid data}
    (v : Parameterized raw d entry l key bits init rt R) (caller : sender < 2^160)
    (h : Deployment.run (init ++ data) sender addr value gas access = .created c s paid) :
    c = rt ∧ Ready d l s := by
  obtain ⟨_,_,bound,rfl,rfl⟩ := v.created h
  refine ⟨rfl,(v.initializes sender addr access _ caller bound).2,?_⟩
  intro k free
  rw [Storage.State.store_other _ _ (show k ≠ key from fun eq => free (.inl (eq.symm ▸ v.inBounds)))]
  rfl

theorem Constructed.fresh {R : Prop} {entry bs sender addr value gas access c paid data}
    (v : Constructed raw d entry l bs init rt R) (caller : sender < 2^160)
    (h : Deployment.run (init ++ data) sender addr value gas access = .created c s paid) :
    c = rt ∧ Ready d l s := by
  obtain ⟨_,_,bound,passed,rfl,rfl⟩ := v.created caller h
  refine ⟨rfl,(v.initializes sender addr access _ caller bound passed).2,?_⟩
  intro k free
  refine Batch.untouched ?_
  rw [Batch.Schedule.atSender,List.map_append,List.mem_append,List.map_map]
  rintro (field | fixed)
  · obtain ⟨b,hb,eq⟩ := List.mem_map.mp field
    obtain ⟨inside,fit⟩ := v.fields b hb
    obtain ⟨p,member,base⟩ := List.mem_map.mp inside
    have valid := (v.safe sender _ caller bound passed).2 b hb
    change Genesis.Endow.key (b.owner.value sender _) b.key = k at eq
    rw [Genesis.Endow.address valid fit,←base] at eq
    exact free (.inr ⟨p,member,by omega⟩)
  · exact free (.inl (v.inBounds k fixed))

/-- An implementation with either a closed or a parameterized constructor.
    The tag is part of the statement requested by the independent checker. -/
inductive Version (raw : List Nat) (d : DSL.Contract) (l : Layout) (init rt : Bytes) :
    Bool → Prop where
  | fixed {xs} : Verified raw d l xs init rt → Version raw d l init rt false
  | parameter {entry key bits} :
      Parameterized raw d entry l key bits init rt → Version raw d l init rt true
  | batch {entry bs} :
      Constructed raw d entry l bs init rt → Version raw d l init rt true

theorem Version.runtime (v : Version raw d l init rt param) : Runtime d l rt := by
  cases v with
  | fixed f => exact f.runtime
  | parameter p => exact p.runtime
  | batch b => exact b.runtime

theorem Version.fresh {sender addr value gas access c paid data}
    (v : Version raw d l init rt param) (caller : sender < 2^160)
    (suffix : param = false → data = [])
    (h : Deployment.run (init ++ data) sender addr value gas access = .created c s paid) :
    c = rt ∧ Ready d l s := by
  cases v with
  | fixed f =>
    rw [suffix rfl,List.append_nil] at h
    exact f.fresh caller h
  | parameter p => exact p.fresh caller h
  | batch b => exact b.fresh caller h

/-- After a successful deployment with *any* suffix, every sequence
    of calls reaches an admissible state of the replacement. The new
    constructor does not run on the old storage. All old fields retain
    their logical value at the switch, new fields read zero. -/
theorem Compatible.migrateVersion {sender addr value gas access c paid data u}
    (upgrade : Compatible d l d' l')
    (stable : Durable l) (stable' : Durable l')
    (before : Version raw d l init rt param) (after : Version raw' d' l' init' rt' param')
    (caller : sender < 2^160) (suffix : param = false → data = [])
    (created : Deployment.run (init ++ data) sender addr value gas access = .created c s paid)
    (earlier : Transactions c s t) (later : Transactions rt' t u) :
    Ready d' l' t ∧ Retained d l d' l' t ∧ Ready d' l' u := by
  obtain ⟨rfl,start⟩ := before.fresh caller suffix created
  obtain ⟨a,b⟩ := upgrade.2 t (before.runtime.transactions stable start earlier)
  exact ⟨a,b,after.runtime.transactions stable' a later⟩

def ReplacementFor (first second : Bool)
    (a : List Nat) (createA rtA : Bytes) (b : List Nat) (createB rtB : Bytes) : Prop :=
  ∃ left fromLayout right toLayout,
    Version a left fromLayout createA rtA first ∧
    Version b right toLayout createB rtB second ∧
    Durable fromLayout ∧ Durable toLayout ∧
    Compatible left fromLayout right toLayout

end Hence.IR.Auto
