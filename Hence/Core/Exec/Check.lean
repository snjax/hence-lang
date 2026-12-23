import Hence.Core.Exec.Rules

/-! One computed check covers exploration, gas, layout and lowering. What it
leaves open is listed as `Condition`s, one per path of the code. -/
namespace Hence.Core
open EVM

namespace Exec

/-- The leaves of one way into the code, with their lowered storage accesses.
A leaf without them is claimed to be void. -/
abbrev Part := List (Leaf × Option Lowered)

/-- The lowered accesses are those of the leaf. -/
def Leaf.lowers (P : Package) (l : Leaf) (L : Lowered) : Bool :=
  match l.lower P with | .ok K => decide (K = L) | .error _ => false

theorem Leaf.lowers_is {P : Package} {l : Leaf} {L : Lowered} (h : l.lowers P L = true) :
    l.lower P = .ok L := by
  unfold lowers at h
  split at h
  · next e => rw [e,of_decide_eq_true h]
  · cases h

def Way.holds (P : Package) (fuel : Nat) (w : Way) (part : Part) : Bool :=
  (match exec (Code.ofBytes P.runtime) fuel (w.route P.spec).start with
    | .ok ls => decide (ls = part.map (·.1))
    | .error _ => false) &&
  part.all fun (l,L?) => l.plain && (w.route P.spec).all (· ∈ l.state.path) &&
    match L? with
    | none => true
    | some L => decide (l.state.need ≤ w.claim P) && l.lowers P L

/-- What the prover owes for one path. -/
def Condition (P : Package) (w : Way) (l : Leaf) : Option Lowered → Prop
  | none => l.Void
  | some L => match w with
  | .method m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → l.Asks P m L.writes σ s
  | _ => l.kind = .reverted ∧ l.data = []

end Exec

open Exec in
def Package.check (P : Package) (fuel : Nat) (parts : List Part) : Bool :=
  P.sane && decide (P.runtime.length < modulus) && P.spec.receive.isNone &&
  decide (parts.length = (ways P.spec).length) &&
  ((ways P.spec).zip parts).all fun (w,part) => w.holds P fuel part

open Exec in
theorem Package.check_sound {P : Package} {fuel : Nat} {parts : List Part}
    (ok : P.check fuel parts = true)
    (all : ∀ x ∈ (ways P.spec).zip parts, ∀ y ∈ x.2, Condition P x.1 y.1 y.2) : P.Runtime := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨sane,size⟩,quiet⟩,len⟩,each⟩ := ok
  refine ⟨size,fun w mem => ?_⟩
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have pair : ((ways P.spec)[i],parts[i]'(len ▸ lt)) ∈ (ways P.spec).zip parts := by
    refine List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip]; omega,?_⟩
    rw [List.getElem_zip]
  have here := each _ pair
  have asks := all _ pair
  generalize parts[i]'(len ▸ lt) = part at here asks
  simp only [Way.holds,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at here
  obtain ⟨run,leaves⟩ := here
  split at run
  · next ls eq =>
    simp only [decide_eq_true_eq] at run
    subst run
    refine ⟨fuel,_,eq,fun l m => ?_,fun l m => ?_,fun l m => ?_⟩
    all_goals
      obtain ⟨⟨l,L?⟩,my,rfl⟩ := List.mem_map.mp m
      obtain ⟨⟨pl,route⟩,rest⟩ := leaves _ my
      have cond := asks _ my
    · exact pl
    all_goals
      match L?, rest, cond with
      | none, _, void => first | exact .inl void | (intro H; exact l.good_void void)
      | some L, rest, cond =>
        rw [Bool.and_eq_true,decide_eq_true_eq] at rest
        obtain ⟨need,low⟩ := rest
        first
        | exact .inr need
        | cases w : (ways P.spec)[i] with
          | brief =>
            rw [w] at cond route
            intro H; exact l.good_other quiet (w := .brief) (.inr rfl) route cond
          | unknown =>
            rw [w] at cond route
            intro H; exact l.good_other quiet (w := .unknown) (.inl rfl) route cond
          | method m =>
            rw [w] at cond route mem
            have mm : m ∈ P.spec.methods := by
              simp only [ways,List.mem_cons,List.mem_map,reduceCtorEq,false_or] at mem
              obtain ⟨x,hx,e⟩ := mem
              cases e; exact hx
            intro H; exact l.good_method sane mm (Leaf.lowers_is low) route cond
  · cases run

end Hence.Core
