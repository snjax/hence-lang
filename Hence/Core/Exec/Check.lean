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

/-- The computed part for one way. A path without lowered accesses is void or
only taken while the contract is locked. -/
def Way.holds (P : Package) (c : Code) (fuel : Nat) (w : Way) (part : Part) : Bool :=
  (match exec c fuel (w.route P.spec).start with
    | .ok ls => decide (ls = part.map (·.1))
    | .error _ => false) &&
  part.all fun (l,L?) => (w.route P.spec).all (· ∈ l.state.path) &&
    match L? with
    | none => !l.held P.guard || decide (l.state.need ≤ w.claim P)
    | some L => decide (l.state.need ≤ w.claim P) && l.lowers P L

/-- What the prover owes for one path. -/
def Condition (P : Package) (w : Way) (l : Leaf) : Option Lowered → Prop
  | none => l.held P.guard = true ∨ l.Void
  | some L => match l.owed with
  | some g => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → P.Free σ s → g.holds σ
  | none => match w with
  | .method m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → P.Free σ s → l.Heeds P m (least m) σ s → l.Asks P m (least m) L.writes σ s
  | .receive m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → P.Free σ s → l.Heeds P m 0 σ s → l.Asks P m 0 L.writes σ s
  | _ => l.kind = .reverted ∧ l.data = []

end Exec

open Exec in
/-- Everything about the paths that is computed, for the code as `c` sees it. -/
def Package.covers (P : Package) (c : Code) (fuel : Nat) (parts : List Part) : Bool :=
  P.sane && P.spec.receive.all (fun m => m.inputs.isEmpty && m.outputs.isEmpty) && decide (parts.length = (ways P.spec).length) &&
  ((ways P.spec).zip parts).all fun (w,part) => w.holds P c fuel part

open Exec in
theorem Package.covers_sound {P : Package} {c : Code} {fuel : Nat} {parts : List Part}
    (ok : P.covers c fuel parts = true)
    (all : ∀ x ∈ (ways P.spec).zip parts, ∀ y ∈ x.2, Condition P x.1 y.1 y.2) :
    ∀ w ∈ ways P.spec, ∃ part ∈ parts, exec c fuel (w.route P.spec).start = .ok (part.map (·.1)) ∧
      (∀ l ∈ part.map (·.1), l.Void ∨ l.state.need ≤ w.claim P) ∧
      ∀ l ∈ part.map (·.1), l.held P.guard = true ∨ l.Proved P := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨sane,bare⟩,len⟩,each⟩ := ok
  intro w mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have pair : ((ways P.spec)[i],parts[i]'(len ▸ lt)) ∈ (ways P.spec).zip parts := by
    refine List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip]; omega,?_⟩
    rw [List.getElem_zip]
  have here := each _ pair
  have asks := all _ pair
  refine ⟨_,List.getElem_mem (len ▸ lt),?_⟩
  generalize parts[i]'(len ▸ lt) = part at here asks
  simp only [Way.holds,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at here
  obtain ⟨run,leaves⟩ := here
  split at run
  · next ls eq =>
    simp only [decide_eq_true_eq] at run
    subst run
    refine ⟨eq,fun l m => ?_,fun l m => ?_⟩
    all_goals
      obtain ⟨⟨l,L?⟩,my,rfl⟩ := List.mem_map.mp m
      obtain ⟨route,rest⟩ := leaves _ my
      have cond := asks _ my
      match L?, rest, cond with
      | none, rest, cond =>
        simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at rest
        first
        | exact cond.imp_right l.proved_void
        | (rcases rest with no | need
           · exact .inl (cond.resolve_left (by rw [no]; nofun))
           · exact .inr need)
      | some L, rest, cond =>
        rw [Bool.and_eq_true,decide_eq_true_eq] at rest
        obtain ⟨need,low⟩ := rest
        first
        | exact .inr need
        | refine .inr ?_
          unfold Condition at cond
          unfold Leaf.Proved
          dsimp only at cond ⊢
          cases owed : l.owed with
          | some g => rw [owed] at cond; exact l.owes_of sane (Leaf.lowers_is low) cond
          | none =>
          rw [owed] at cond
          dsimp only at cond ⊢
          cases w : (ways P.spec)[i] with
          | brief =>
            rw [w] at cond route
            exact l.fine_other (w := .brief) (.inr rfl) route cond
          | unknown =>
            rw [w] at cond route
            exact l.fine_other (w := .unknown) (.inl rfl) route cond
          | method m =>
            rw [w] at cond route mem
            have mm : m ∈ P.spec.methods := by
              simp only [ways,List.mem_cons,List.mem_append,List.mem_map,reduceCtorEq,false_or,and_false,exists_false,
                or_false] at mem
              obtain ⟨x,hx,e⟩ := mem
              cases e; exact hx
            intro H; exact l.fine_method sane mm (Leaf.lowers_is low) route cond
          | receive m =>
            rw [w] at cond route mem
            have mm : P.spec.receive = some m := by
              simp only [ways,List.mem_cons,List.mem_append,List.mem_map,reduceCtorEq,false_or,and_false,exists_false] at mem
              obtain ⟨x,hx,e⟩ := mem
              cases e; exact Option.mem_toList.mp hx
            rw [mm] at bare
            simp only [Option.all_some,Bool.and_eq_true,List.isEmpty_iff] at bare
            intro H; exact l.fine_receive sane mm bare.1 bare.2 (Leaf.lowers_is low) route cond
  · cases run

open Exec in
/-- The computed part of a contract that calls nobody. -/
def Package.check (P : Package) (fuel : Nat) (parts : List Part) : Bool :=
  P.covers (Code.ofBytes P.runtime) fuel parts && decide (P.runtime.length < modulus) &&
  P.guard.isNone && P.limits.isEmpty && parts.all (·.all fun (l,_) => l.plain && l.state.sent.isEmpty && l.owed.isNone)

open Exec in
theorem Package.check_sound {P : Package} {fuel : Nat} {parts : List Part}
    (ok : P.check fuel parts = true)
    (all : ∀ x ∈ (ways P.spec).zip parts, ∀ y ∈ x.2, Condition P x.1 y.1 y.2) : P.Runtime := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,List.all_eq_true,
    List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨ok,size⟩,free⟩,any⟩,simple⟩ := ok
  refine ⟨size,fun w mem => ?_⟩
  obtain ⟨part,my,run,bound,fine⟩ := covers_sound ok all w mem
  have simple := simple part my
  refine ⟨fuel,_,run,fun l m => ?_,bound,fun l m => ?_⟩
  all_goals obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  · exact (simple x mx).1.1
  · have := (fine _ m).resolve_left (by rw [free]; nofun)
    unfold Leaf.Proved at this
    rw [(simple x mx).2] at this
    intro H; exact Leaf.Fine.good this free any (simple x mx).1.2

end Hence.Core
