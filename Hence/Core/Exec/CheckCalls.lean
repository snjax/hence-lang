import Hence.Core.Exec.Check
import Hence.Core.Exec.Frames

/-! The computed check of a contract that calls others. -/
namespace Hence.Core
open Exec

/-- The code is explored with its lock and its loops, and every path treats the
lock well. Whatever it creates can be built under CREATE. -/
def Package.checkCalls (P : Package) (cuts : List Cut) (fuel : Nat) (parts : List Part) : Bool :=
  P.covers (P.code.cutting cuts) fuel parts && P.windows.isEmpty &&
  parts.all (·.all fun (l,_) => match l.owed with
    | none => l.locked P.guard
    | some _ => l.free P.guard) &&
  (P.children.all fun x => isolated (Code.ofBytes x.2) fuel {}) && P.limits.all P.houses

theorem Exec.Leaf.free_held {guard : Option Nat} {l : Leaf} (a : l.free guard = true) (b : l.held guard = true) : False := by
  unfold free held at *
  cases guard with
  | none => contradiction
  | some g => simp_all

theorem Package.checkCalls_sound {P : Package} {cuts : List Cut} {fuel : Nat} {parts : List Part}
    (ok : P.checkCalls cuts fuel parts = true) (limited : P.spec.Limited P.limits)
    (all : ∀ x ∈ (ways P.spec).zip parts, ∀ y ∈ x.2, Condition P x.1 y.1 y.2) : P.Checked := by
  simp only [checkCalls,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨ok,single⟩,locks⟩,kids⟩,housed⟩ := ok
  refine ⟨single,fun w mem => ?_,fun x m => Quiet.of_check (kids x m),limited,housed⟩
  obtain ⟨part,my,run,bound,fine⟩ := covers_sound ok all w mem
  refine ⟨cuts,fuel,_,run,bound,fun l m => ?_⟩
  have fine := fine l m
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  have lock := locks part my x mx
  unfold Leaf.Settled
  unfold Leaf.Proved at fine
  split
  · next e => rw [e] at lock fine; exact ⟨lock,fine⟩
  · next g e => rw [e] at lock fine; exact ⟨lock,fine.resolve_left fun h => Leaf.free_held lock h⟩

end Hence.Core
