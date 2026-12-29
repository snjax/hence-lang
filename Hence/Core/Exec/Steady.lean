import Hence.Core.Exec.Entry

/-! Storage words that an invariant fixes, such as a name that only the constructor writes. Loops over such a word have a known
number of rounds. -/
namespace Hence.Core
open EVM World

/-- The number that an invariant gives this table without keys. -/
def Spec.Rule.gives (t : String) : Spec.Rule → Option Nat
  | .holds (.op .eq (.read u []) (.lit n)) | .holds (.op .eq (.lit n) (.read u [])) => if u = t then some n else none
  | _ => none

def Spec.pinned (p : Core.Spec) (t : String) : Option Nat := p.invariants.findSome? (·.rule.gives t)

theorem Spec.Rule.gives_holds {r : Spec.Rule} {t : String} {n : Nat} {s : Spec.State} (h : r.gives t = some n) (holds : r.Holds s) :
    s t [] = n := by
  unfold gives at h
  split at h
  all_goals
    first
    | cases h; done
    | split at h
      · next e =>
        cases h
        subst e
        simpa [Holds,Spec.Expr.True,Spec.Expr.eval,Spec.evalAll,Spec.Op.apply,eq_comm] using holds
      · cases h

theorem Spec.pinned_is {p : Core.Spec} {t : String} {n : Nat} {s : Spec.State} (h : p.pinned t = some n) (valid : Spec.Valid p s) :
    s t [] = n := by
  obtain ⟨i,mem,h⟩ := List.exists_of_findSome?_eq_some h
  exact Spec.Rule.gives_holds h (valid.2 i mem)

namespace Package
variable (P : Package)

/-- The state with every number that an invariant gives. -/
def still : Spec.State := fun t _ => (P.spec.pinned t).getD 0

/-- The slots of the contract's own fields whose whole word is known, with this word. -/
def steady : List (Nat × Nat) :=
  P.layout.entries.zipIdx.flatMap fun (e,i) => match e with
    | .scalar slots => slots.zipIdx.filterMap fun (slot,f) =>
      let here := P.among i f
      if slot < modulus && !here.isEmpty && here.all fun x => x.2.part.keys [] == [] && (P.spec.pinned x.1).isSome then some (slot,P.cells P.still ⟨i,[],f⟩) else none
    | _ => []

theorem steady_is [H : Hash] {asked : List EVM.Bytes} {store : Nat → Nat} {s : Spec.State} {left : Nat → Nat}
    (stands : Storage.Represents P.layout asked store (P.cells s) left) (valid : Spec.Valid P.spec s) :
    ∀ x ∈ P.steady, x.1 < modulus ∧ store x.1 = x.2 := by
  intro x mem
  obtain ⟨⟨e,i⟩,found,mem⟩ := List.mem_flatMap.mp mem
  have at_ := List.mem_zipIdx_iff_getElem?.mp found
  clear found
  dsimp only at mem at_
  split at mem
  · next slots =>
    obtain ⟨⟨slot,f⟩,put,eq⟩ := List.mem_filterMap.mp mem
    have put := List.mem_zipIdx_iff_getElem?.mp put
    dsimp only at eq put
    split at eq
    · next ok =>
      cases eq
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
      obtain ⟨⟨small,_⟩,all⟩ := ok
      have lt : f < slots.length := (List.getElem?_eq_some_iff.mp put).1
      have entry : P.layout.entries[(⟨i,[],f⟩ : Storage.Cell).entry]? = some (.scalar slots) := at_
      have there : P.layout.slot ⟨i,[],f⟩ = slot := by
        unfold Storage.Layout.slot
        rw [entry]
        change slots[f]?.getD 0 = slot
        rw [put]; rfl
      refine ⟨small,?_⟩
      rw [← there,stands.read ⟨_,entry,rfl,lt⟩ (by
        unfold Storage.Layout.Asked Storage.Layout.preimages
        rw [entry]; exact nofun)]
      unfold cells
      have same : ∀ xs : List (String × Place), (∀ x ∈ xs, (x.2.part.keys [] == []) = true ∧ (P.spec.pinned x.1).isSome = true) →
          xs.foldr (fun (t,p) w => p.part.at [] (s t (p.part.keys [])) <<< p.shift ||| w) 0 =
            xs.foldr (fun (t,p) w => p.part.at [] (P.still t (p.part.keys [])) <<< p.shift ||| w) 0 := by
        intro xs each
        induction xs with
        | nil => rw [List.foldr_nil,List.foldr_nil]
        | cons x xs ih =>
          obtain ⟨n,known⟩ := Option.isSome_iff_exists.mp (each x List.mem_cons_self).2
          rw [List.foldr_cons,List.foldr_cons,ih fun y m => each y (List.mem_cons_of_mem _ m)]
          have none_ : x.2.part.keys [] = [] := eq_of_beq (each x List.mem_cons_self).1
          have here : s x.1 [] = P.still x.1 [] := by
            rw [Spec.pinned_is known valid]
            unfold still
            rw [known]; rfl
          obtain ⟨t,p⟩ := x
          dsimp only at none_ here ⊢
          rw [none_,here]
      exact same _ all
    · cases eq
  · cases mem

end Package

namespace Exec
variable [H : Hash] {ρ : Val}

/-- Facts about the storage at entry. While a contract with a lock is busy its storage need not make sense, so there are none for it. -/
def _root_.Hence.Core.Package.known (P : Package) : Route :=
  if P.guard = none then P.steady.map fun (k,v) => .test (.bin .eq (.sel 0 (.lit k)) (.lit v)) true else []

theorem known_holds {P : Package} {asked : List EVM.Bytes} {left : Nat → Nat} (wf : ρ.WF)
    (stands : P.guard = none → ∃ s, Storage.Represents P.layout asked (ρ.store 0) (P.cells s) left ∧ Spec.Valid P.spec s) :
    ∀ x ∈ P.known, x.holds ρ := by
  intro x mem
  unfold Package.known at mem
  split at mem
  · next free =>
    obtain ⟨⟨k,v⟩,listed,eq⟩ := List.mem_map.mp mem
    obtain ⟨s,stands,valid⟩ := stands free
    obtain ⟨small,is⟩ := P.steady_is stands valid _ listed
    subst eq
    dsimp only at small is
    change flag (ρ.store 0 (k % modulus) = v % modulus) ≠ 0
    rw [Nat.mod_eq_of_lt small,is,Nat.mod_eq_of_lt (is ▸ wf.store 0 k small)]
    unfold flag
    rw [if_pos rfl]
    decide
  · cases mem

end Exec
end Hence.Core
