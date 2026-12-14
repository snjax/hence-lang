import FormalEVM.IR.ServiceWords
import FormalEVM.IR.Dispatch
import FormalEVM.EVM.Keccak

namespace FormalEVM.IR.ServiceRoute
open EVM DSL.Service

def tag (e : Endpoint) : Nat := methodID e.canonical

def route (p : Program) (i : Input) := p.route methodID (i.data.map UInt8.toNat)

def matchesFor (p : Program) (i : Input) :=
  p.endpoints.filter fun e => tag e == Region.sig i

private theorem bytes (bs : Bytes) :
    (bs.map UInt8.toNat).any (· ≥ 256) = false := by
  apply List.any_eq_false.mpr
  intro n h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact fun h => Nat.not_le_of_gt x.toNat_lt (of_decide_eq_true h)

private theorem singleton {α β : Type} [DecidableEq β] {xs : List α} {x : α} (f : α → β)
    (keys : (xs.map f).Nodup) (member : x ∈ xs) : xs.filter (fun y => f y == f x) = [x] := by
  induction xs with
  | nil => simp at member
  | cons y ys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp keys
    rcases List.mem_cons.mp member with rfl | later
    · have miss : ys.filter (fun z => f z == f x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z mem eq
        exact fresh (List.mem_map.mpr ⟨z,mem,eq_of_beq eq⟩)
      simp [miss]
    · have ne : f y ≠ f x := fun eq => fresh (List.mem_map.mpr ⟨x,later,eq.symm⟩)
      simp [ne,ih rest later]

theorem names {p : Program} (valid : p.valid = true) :
    (p.endpoints.map Endpoint.name).Nodup := by
  simp only [Program.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  simpa only [Program.declarations,Program.endpoints,List.map_append,List.map_map,Function.comp_def]
    using valid.1.1.2

variable {p : Program} {i : Input} {e : Endpoint} {args : List Nat} {name : String}

theorem empty_iff : (route p i).1 = .empty ↔ i.data = [] := by
  simp [route,Program.receive_iff]

theorem empty (h : i.data = []) : route p i = (.empty,[]) := by
  simp [route,Program.route,h]

theorem short (nonempty : i.data ≠ []) (tiny : i.data.length < 4) :
    route p i = (.invalid,[]) := by
  simp [route,Program.route,nonempty,tiny]

/-- No uniqueness or well-formedness assumption. A named call requires
    exactly one signature and a complete sequence of valid words. -/
theorem singleton_iff :
    route p i = (.named name,args) ↔
      4 ≤ i.data.length ∧ ∃ e, matchesFor p i = [e] ∧ e.name = name ∧
        decode e.types ((i.data.drop 4).map UInt8.toNat) = some args := by
  by_cases long : 4 ≤ i.data.length
  · have nonempty : i.data ≠ [] := fun h => by simp [h] at long
    simp only [route,Program.route,List.isEmpty_iff,List.map_eq_nil_iff,nonempty,
      ↓reduceIte,List.length_map,decide_eq_false (Nat.not_lt.mpr long),
      bytes,Bool.or_self,Bool.false_eq_true,word_read long,← List.map_drop,long,true_and,
      matchesFor,tag,Region.sig]
    split
    · next e found =>
      rw [found]
      cases h : decode e.types ((i.data.drop 4).map UInt8.toNat) <;> simp [-List.map_drop,h]
    · next xs failed =>
      simp only [Prod.mk.injEq,reduceCtorEq,false_and,false_iff,not_exists]
      intro e h
      exact failed e h.1
  · obtain h | h := Classical.em (i.data = [])
    · simp [empty (p := p) (i := i) h,long]
    · simp [short (p := p) (i := i) h (Nat.lt_of_not_le long),long]

theorem resolve (tags : (p.endpoints.map tag).Nodup) (member : e ∈ p.endpoints)
    (long : 4 ≤ i.data.length) (hit : Region.sig i = tag e) :
    route p i = match decode e.types ((i.data.drop 4).map UInt8.toNat) with
    | some xs => (.named e.name,xs)
    | none => (.invalid,[]) := by
  have nonempty : i.data ≠ [] := fun h => by simp [h] at long
  have one := singleton tag tags member
  unfold tag at one
  change EVM.read 4 i.data = methodID e.canonical at hit
  simp only [route,Program.route,List.isEmpty_iff,List.map_eq_nil_iff,nonempty,
    ↓reduceIte,List.length_map,decide_eq_false (Nat.not_lt.mpr long),
    bytes,Bool.or_self,Bool.false_eq_true,word_read long,← List.map_drop,hit,one]
  cases decode e.types ((i.data.drop 4).map UInt8.toNat) <;> rfl

theorem named_iff (valid : p.valid = true) (tags : (p.endpoints.map tag).Nodup)
    (member : e ∈ p.endpoints) :
    route p i = (.named e.name,args) ↔
      4 ≤ i.data.length ∧ Region.sig i = tag e ∧
        decode e.types ((i.data.drop 4).map UInt8.toNat) = some args := by
  rw [singleton_iff]
  constructor
  · rintro ⟨long,f,one,same,decoded⟩
    have seen : f ∈ matchesFor p i := by simp [one]
    obtain ⟨mem,hit⟩ := List.mem_filter.mp seen
    have unique := singleton Endpoint.name (names valid) member
    have equal : f ∈ [e] := by
      rw [← unique]
      exact List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr same⟩
    obtain rfl := List.mem_singleton.mp equal
    exact ⟨long,(eq_of_beq hit).symm,decoded⟩
  · rintro ⟨long,hit,decoded⟩
    refine ⟨long,e,?_,rfl,decoded⟩
    rw [matchesFor,hit]
    exact singleton tag tags member

end FormalEVM.IR.ServiceRoute
