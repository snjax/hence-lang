import Hence.Core.Exec.Check
import Hence.Core.Exec.Frames

/-! The computed check of a contract that calls others. -/
namespace Hence.Core
open Exec

/-- What a path must not do with the lock. A path without a table is taken by nobody,
or only while the contract is closed. -/
def Exec.Leaf.guarded (P : Package) (doors : List Nat) (l : Leaf) (table : Bool) : Bool :=
  if table then match l.owed with
    | none => l.locked P doors
    | some _ => l.free P doors
  else !l.held P doors || l.owed.isNone && l.locked P doors

/-- The code is explored with its lock and its loops, and every path treats the
lock well. Whatever it creates can be built under CREATE. -/
def Package.checkCalls (P : Package) (cuts : List Cut) (fuel : Nat) (parts : List Part) : Bool :=
  P.covers (P.code.cutting cuts) fuel parts &&
  (((ways P.spec).zip parts).all fun (w,part) => part.all fun (l,L?) => l.guarded P (w.doors P) L?.isSome) &&
  (P.children.all fun x => isolated (Code.ofBytes x.2) fuel {}) && P.limits.all P.houses

theorem Package.checkCalls_sound {P : Package} {cuts : List Cut} {fuel : Nat} {parts : List Part}
    (ok : P.checkCalls cuts fuel parts = true) (limited : P.spec.Limited P.limits)
    (all : ∀ x ∈ (ways P.spec).zip parts, ∀ y ∈ x.2, Condition P x.1 y.1 y.2) : P.Checked := by
  simp only [checkCalls,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨ok,locks⟩,kids⟩,housed⟩ := ok
  refine ⟨fun w mem => ?_,fun x m => Quiet.of_check (kids x m),limited,housed⟩
  obtain ⟨part,my,run,bound,fine⟩ := covers_sound ok all w mem
  refine ⟨cuts,fuel,_,run,bound,fun l m => ?_⟩
  obtain ⟨⟨l,L?⟩,mx,rfl⟩ := List.mem_map.mp m
  have fine := fine _ mx
  have lock := locks _ my _ mx
  unfold Leaf.guarded at lock
  unfold Leaf.Settled
  dsimp only at fine lock ⊢
  cases L? with
  | none =>
    rcases fine with held | void
    · rw [Option.isSome_none,ite_eq_right (by decide),held] at lock
      simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,Option.isNone_iff_eq_none] at lock
      rw [lock.1]
      exact .inr ⟨lock.2,.inl held⟩
    · exact .inl void
  | some L =>
    rw [Option.isSome_some,ite_eq_left rfl] at lock
    unfold Leaf.Proved at fine
    refine .inr ?_
    split
    · next e => rw [e] at lock fine; exact ⟨lock,.inr fine⟩
    · next g e => rw [e] at lock fine; exact ⟨lock,fine⟩

end Hence.Core
