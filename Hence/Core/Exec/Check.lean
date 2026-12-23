import Hence.Core.Exec.Rules

/-! One computed check covers exploration, gas, layout and lowering. What it
leaves open is listed as `Condition`s, one per path of the code. -/
namespace Hence.Core
open EVM

namespace Exec

/-- Why a path of the code is in order. -/
inductive Basis where
  /-- It is only taken while the contract is locked. -/
  | closed
  /-- No call takes it. So neither its gas nor what it does with the lock matters. -/
  | void
  /-- It does what the specification says, in terms of these storage accesses. -/
  | table (L : Lowered)

/-- The leaves of one way into the code, each with its basis. -/
abbrev Part := List (Leaf × Basis)

/-- The lowered accesses are those of the leaf. -/
def Leaf.lowers (P : Package) (l : Leaf) (L : Lowered) : Bool :=
  match l.lower P with | .ok K => decide (K = L) | .error _ => false

theorem Leaf.lowers_is {P : Package} {l : Leaf} {L : Lowered} (h : l.lowers P L = true) :
    l.lower P = .ok L := by
  unfold lowers at h
  split at h
  · next e => rw [e,of_decide_eq_true h]
  · cases h

/-- The computed part for one way. -/
def Way.holds (P : Package) (N : Needs) (c : Code) (fuel : Nat) (w : Way) (part : Part) : Bool :=
  (match exec c fuel (Route.start (w.given N ++ w.route P.spec)) with
    | .ok ls => decide (ls = part.map (·.1))
    | .error _ => false) &&
  part.all fun (l,b) => (w.route P.spec).all (· ∈ l.state.path) &&
    match b with
    | .closed => l.held P (w.doors P) && decide (l.state.need ≤ w.claim P)
    | .void => true
    | .table L => decide (l.state.need ≤ w.claim P) && l.lowers P L

/-- What the prover owes for one path. -/
def Condition (P : Package) (w : Way) (l : Leaf) : Basis → Prop
  | .closed => True
  | .void => l.Void
  | .table L => match l.owed with
  | some .window => match w with
    | .method m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
        l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → L.Later P σ s → l.Offers P m (least m) L.writes σ s
    | .receive m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
        l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → L.Later P σ s → l.Offers P m 0 L.writes σ s
    | _ => False
  | some g => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → g.holds σ
  | none => match w with
  | .method m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → L.Later P σ s → l.Heeds P m (least m) σ s →
        l.Asks P m (least m) L.writes σ s
  | .receive m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → L.Later P σ s → l.Heeds P m 0 σ s →
        l.Asks P m 0 L.writes σ s
  | _ => l.kind = .reverted ∧ l.data = []

theorem way_method {p : Core.Spec} {m : Spec.Method} (mem : Way.method m ∈ ways p) : m ∈ p.methods := by
  simp only [ways,List.mem_cons,List.mem_append,List.mem_map,reduceCtorEq,false_or,and_false,exists_false,
    or_false] at mem
  obtain ⟨x,hx,e⟩ := mem
  cases e; exact hx

theorem way_receive {p : Core.Spec} {m : Spec.Method} (mem : Way.receive m ∈ ways p) : p.receive = some m := by
  simp only [ways,List.mem_cons,List.mem_append,List.mem_map,reduceCtorEq,false_or,and_false,exists_false] at mem
  obtain ⟨x,hx,e⟩ := mem
  cases e; exact Option.mem_toList.mp hx

end Exec

open Exec in
/-- Everything about the paths that is computed, for the code as `c` sees it. -/
def Package.covers (P : Package) (N : Needs) (c : Code) (fuel : Nat) (parts : List Part) : Bool :=
  P.sane && P.spec.receive.all (fun m => m.inputs.isEmpty && m.outputs.isEmpty) && decide (parts.length = (ways P.spec).length) &&
  ((ways P.spec).zip parts).all fun (w,part) => w.holds P N c fuel part

open Exec in
theorem Package.covers_sound {P : Package} {N : Needs} {c : Code} {fuel : Nat} {parts : List Part}
    (ok : P.covers N c fuel parts = true)
    (all : ∀ x ∈ (ways P.spec).zip parts, ∀ y ∈ x.2, Condition P x.1 y.1 y.2) :
    ∀ w ∈ ways P.spec, ∃ part, (w,part) ∈ (ways P.spec).zip parts ∧ exec c fuel (Route.start (w.given N ++ w.route P.spec)) = .ok (part.map (·.1)) ∧
      (∀ l ∈ part.map (·.1), l.Void ∨ l.state.need ≤ w.claim P) ∧
      ∀ x ∈ part, match x.2 with
        | .closed => x.1.held P (w.doors P) = true
        | .void => x.1.Void
        | .table _ => x.1.Proved P (w.doors P) := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨sane,bare⟩,len⟩,each⟩ := ok
  intro w mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have pair : ((ways P.spec)[i],parts[i]'(len ▸ lt)) ∈ (ways P.spec).zip parts := by
    refine List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip]; omega,?_⟩
    rw [List.getElem_zip]
  have here := each _ pair
  have asks := all _ pair
  refine ⟨_,pair,?_⟩
  generalize parts[i]'(len ▸ lt) = part at here asks
  simp only [Way.holds,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at here
  obtain ⟨run,leaves⟩ := here
  split at run
  · next ls eq =>
    simp only [decide_eq_true_eq] at run
    subst run
    have bound (x) (my : x ∈ part) : x.1.Void ∨ x.1.state.need ≤ (ways P.spec)[i].claim P := by
      obtain ⟨l,b⟩ := x
      have rest := (leaves _ my).2
      have cond := asks _ my
      match b, rest, cond with
      | .closed, rest, _ =>
        rw [Bool.and_eq_true,decide_eq_true_eq] at rest
        exact .inr rest.2
      | .void, _, cond => exact .inl cond
      | .table L, rest, cond =>
        rw [Bool.and_eq_true,decide_eq_true_eq] at rest
        exact .inr rest.1
    refine ⟨eq,fun l m => ?_,fun x my => ?_⟩
    · obtain ⟨x,my,rfl⟩ := List.mem_map.mp m
      exact bound x my
    · obtain ⟨l,b⟩ := x
      obtain ⟨route,rest⟩ := leaves _ my
      have cond := asks _ my
      match b, rest, cond with
      | .closed, rest, _ => exact (Bool.and_eq_true _ _ ▸ rest).1
      | .void, _, cond => exact fun {_} => cond
      | .table L, rest, cond =>
        rw [Bool.and_eq_true,decide_eq_true_eq] at rest
        obtain ⟨need,low⟩ := rest
        · unfold Condition at cond
          unfold Leaf.Proved
          dsimp only at cond ⊢
          cases owed : l.owed with
          | some g =>
            rw [owed] at cond
            cases g with
            | window =>
              dsimp only at cond ⊢
              generalize (ways P.spec)[i] = w at cond route mem
              cases w with
              | brief | unknown => exact cond.elim
              | method m =>
                intro H; exact l.shows_method sane (way_method mem) (Leaf.lowers_is low) owed route cond
              | receive m =>
                have mm := way_receive mem
                rw [mm] at bare
                simp only [Option.all_some,Bool.and_eq_true,List.isEmpty_iff] at bare
                intro H; exact l.shows_receive sane mm bare.1 (Leaf.lowers_is low) owed route cond
            | start | round =>
              intro H; exact l.owes_of sane (Leaf.lowers_is low) owed (by unfold Leaf.loops; rw [owed]) cond
          | none =>
          rw [owed] at cond
          dsimp only at cond ⊢
          cases w : (ways P.spec)[i] with
          | brief =>
            rw [w] at cond route
            intro H; exact l.fine_other (w := .brief) (.inr rfl) route cond
          | unknown =>
            rw [w] at cond route
            intro H; exact l.fine_other (w := .unknown) (.inl rfl) route cond
          | method m =>
            rw [w] at cond route mem
            intro H; exact l.fine_method sane (way_method mem) (Leaf.lowers_is low) owed route cond
          | receive m =>
            rw [w] at cond route mem
            have mm := way_receive mem
            rw [mm] at bare
            simp only [Option.all_some,Bool.and_eq_true,List.isEmpty_iff] at bare
            intro H; exact l.fine_receive sane mm bare.1 bare.2 (Leaf.lowers_is low) owed route cond
  · cases run

open Exec in
/-- The computed part of a contract that calls nobody. -/
def Package.check (P : Package) (fuel : Nat) (parts : List Part) : Bool :=
  P.covers [] (Code.ofBytes P.runtime) fuel parts && decide (P.runtime.length < modulus) &&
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
  rw [given_nil] at run
  have simple := simple part (List.of_mem_zip my).2
  refine ⟨fuel,_,run,fun l m => ?_,bound,fun l m => ?_⟩
  all_goals obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  · exact (simple x mx).1.1
  · obtain ⟨⟨plain,alone⟩,ends⟩ := simple x mx
    have fine := fine _ mx
    split at fine
    · unfold Leaf.held at fine; rw [free] at fine; contradiction
    · intro H σ s h; exact (fine σ h.wf h.path).elim
    · have this := fine
      unfold Leaf.Proved at this
      rw [ends] at this
      unfold Leaf.plain at plain
      simp only [Bool.and_eq_true,decide_eq_true_eq] at plain
      intro H; exact Leaf.Fine.good this free any alone plain.1.1

end Hence.Core
