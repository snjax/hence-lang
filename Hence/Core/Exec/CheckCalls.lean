import Hence.Core.Exec.Check
import Hence.Core.Exec.Frames

/-! The computed check of a contract that calls others. -/
namespace Hence.Core
open Exec

/-- The path treats the lock well. -/
def Exec.Leaf.minds (P : Package) (doors : List Nat) (l : Leaf) : Bool :=
  match l.owed with
  | none => l.locked P doors
  | some _ => l.free P doors

/-- Every path that somebody takes treats the lock well. While the contract is locked,
nobody reaches a loop or a call. -/
def Exec.Leaf.guarded (P : Package) (doors : List Nat) (l : Leaf) : Basis → Bool
  | .closed => l.owed.isNone && l.locked P doors
  | .void => true
  | .table _ | .barred _ | .fitted .. => l.minds P doors

/-- The code is explored with its lock and its loops, and every path treats the
lock well. Whatever it creates can be built under CREATE. -/
def Package.checkCalls (P : Package) (N : Needs) (helps : List Help) (cuts : List Cut) (fuel : Nat) (parts : List Part) : Bool :=
  P.covers N ((P.code helps).cutting cuts) fuel parts &&
  (((ways P.spec).zip parts).all fun (w,part) => part.all fun (l,b) => l.guarded P (w.doors P) b) &&
  (P.children.all fun x => isolated (Code.ofBytes x.2) startFuel (initRoute x.2.length).start) && P.limits.all P.houses

theorem Package.checkCalls_sound {P : Package} {N : Needs} {helps : List Help} {cuts : List Cut} {fuel : Nat} {parts : List Part}
    (ok : P.checkCalls N helps cuts fuel parts = true) (limited : P.spec.Limited P.limits) (aided : P.Aided helps)
    (all : ∀ x ∈ (ways P.spec).zip parts, ∀ y ∈ x.2, Condition P x.1 y.1 y.2) : P.CheckedFor N helps := by
  simp only [checkCalls,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨ok,locks⟩,kids⟩,housed⟩ := ok
  have complete : P.housed = true := by
    simp only [covers,sane,Bool.and_eq_true] at ok
    exact ok.1.1.1.1.2
  refine ⟨fun w mem => ?_,fun x m => Quiet.of_check (kids x m),complete,limited,housed,aided⟩
  obtain ⟨part,my,run,bound,fine⟩ := covers_sound ok all w mem
  refine ⟨cuts,fuel,_,run,bound,fun l m => ?_⟩
  obtain ⟨⟨l,b⟩,mx,rfl⟩ := List.mem_map.mp m
  have fine := fine _ mx
  have lock := locks _ my _ mx
  unfold Leaf.guarded at lock
  unfold Leaf.Settled
  dsimp only at fine lock ⊢
  cases b with
  | closed =>
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at lock
    rw [lock.1]
    exact .inr ⟨lock.2,.inl fine⟩
  | void => exact .inl fine
  | table | barred | fitted =>
    unfold Leaf.minds at lock
    unfold Leaf.Proved at fine
    refine .inr ?_
    split
    · next e => rw [e] at lock fine; exact ⟨lock,.inr fine⟩
    · next g e => rw [e] at lock fine; exact ⟨lock,fine⟩

end Hence.Core
