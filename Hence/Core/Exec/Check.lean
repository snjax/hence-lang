import Hence.Core.Exec.Fitting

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
  /-- The invariants exclude it, as these accesses show. Others need not fit the layout. -/
  | barred (L : Lowered)
  /-- Values that it stored on the way fit their bits, as the first accesses show. Then it does what the specification says,
  in terms of the second ones. -/
  | fitted (fs : List (W × Nat)) (K L : Lowered)

/-- The leaves of one way into the code, each with its basis. -/
abbrev Part := List (Leaf × Basis)

/-- The lowered accesses are those of the leaf. -/
def Leaf.lowers (P : Package) (R : String → Place → Nat) (l : Leaf) (L : Lowered) : Bool :=
  match l.lower P R with | .ok K => decide (K = L) | .error _ => false

theorem Leaf.lowers_is {P : Package} {l : Leaf} {L : Lowered} (h : l.lowers P P.room L = true) :
    l.lower P P.room = .ok L := by
  unfold lowers at h
  split at h
  · next e => rw [e,of_decide_eq_true h]
  · cases h

/-- The computed part for one way. -/
def Way.holds (P : Package) (N : Needs) (c : Code) (fuel : Nat) (w : Way) (part : Part) : Bool :=
  (match exec c fuel (Route.start (w.begin P N)) with
    | .ok ls => decide (ls = part.map (·.1))
    | .error _ => false) &&
  let widths := P.widths
  part.all fun (l,b) => (w.route P.spec).all (· ∈ l.state.path) &&
    match b with
    | .closed => l.held P (w.doors P) && decide (l.state.need ≤ w.claim P)
    | .void => true
    | .table L => decide (l.state.need ≤ w.claim P) && l.lowers P (P.wide widths) L
    | .barred L => decide (l.state.need ≤ w.claim P) && decide (l.glimpse P (P.wide widths) = L)
    | .fitted fs K L => decide (l.state.need ≤ w.claim P) && ((l.owing fs).lowers P (P.wide widths) K && (l.knowing fs).lowers P (P.wide widths) L)

/-- A path does what the specification says, in terms of these storage accesses. -/
def Tabled (P : Package) (w : Way) (l : Leaf) (L : Lowered) : Prop :=
  match l.owed with
  | some .window => match w with
    | .method m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
        l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → L.Later P σ s → l.Spends P σ → l.Offers P m (least P m) L.writes σ s
    | .receive m | .other m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
        l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → L.Later P σ s → l.Spends P σ → l.Offers P m 0 L.writes σ s
    | _ => False
  | some g => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → g.holds σ
  | none => match w with
  | .method m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → L.Later P σ s → l.Spends P σ → l.Answered P σ → l.Heeds P m (least P m) σ s →
        l.Asks P m (least P m) L.writes σ s
  | .receive m | .other m => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → L.Later P σ s → l.Spends P σ → l.Answered P σ → l.Heeds P m 0 σ s →
        l.Asks P m 0 L.writes σ s
  | _ => l.kind = .reverted ∧ l.data = .parts []

/-- What the prover owes for one path. -/
def Condition (P : Package) (w : Way) (l : Leaf) : Basis → Prop
  | .closed => True
  | .void => l.Void
  | .barred L => ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s →
      l.state.holds σ → L.Holds σ s → P.Free (w.doors P) σ s → False
  | .table L => Tabled P w l L
  | .fitted fs K L => Tabled P w (l.owing fs) K ∧ Tabled P w (l.knowing fs) L

theorem Leaf.barred {P : Package} {doors : List Nat} {l : Leaf} (sane : P.sane = true)
    (no : ∀ [Hash] (σ : Val) (s : Spec.State), σ.WF → Spec.Valid P.spec s → l.state.holds σ →
      (l.glimpse P P.room).Holds σ s → P.Free doors σ s → False) : l.Proved P doors := by
  unfold Leaf.Proved
  split
  · intro H σ s h free _ _; exact (no σ s h.wf h.valid h.path (glimpse_holds sane h.toPlaced h.fixed (.of_proper h.proper)) free).elim
  · intro H σ s h free; exact (no σ s h.wf h.valid h.path (glimpse_holds sane h.toPlaced h.fixed (.of_proper h.proper)) free).elim

theorem rest_receive {p : Core.Spec} {m : Spec.Method} (h : p.receiver = some m) : p.receive = some m := by
  unfold Spec.receiver at h
  split at h
  · exact h
  · cases h

theorem way_receive {p : Core.Spec} {m : Spec.Method} (mem : Way.receive m ∈ ways p) : p.receive = some m := by
  unfold ways at mem
  split at mem
  · next r =>
    simp only [List.mem_cons,List.mem_map,reduceCtorEq,false_or,and_false,exists_false,or_false,Way.receive.injEq] at mem
    rw [mem]; exact rest_receive r
  · simp only [List.mem_cons,List.mem_append,List.mem_map,reduceCtorEq,false_or,and_false,exists_false] at mem
    obtain ⟨x,hx,e⟩ := mem
    cases e; exact Option.mem_toList.mp hx

theorem way_other {p : Core.Spec} {m : Spec.Method} (mem : Way.other m ∈ ways p) : p.receiver = some m := by
  unfold ways at mem
  split at mem
  · next r =>
    simp only [List.mem_cons,List.mem_map,reduceCtorEq,false_or,and_false,exists_false,or_false,Way.other.injEq] at mem
    rw [mem]; exact r
  · simp only [List.mem_cons,List.mem_append,List.mem_map,reduceCtorEq,false_or,and_false,exists_false] at mem

theorem way_closed {p : Core.Spec} {w : Way} (mem : w ∈ ways p) (way : w = .brief ∨ w = .unknown) : p.receiver = none := by
  unfold ways at mem
  split at mem
  · rcases way with rfl | rfl <;>
      simp only [List.mem_cons,List.mem_map,reduceCtorEq,false_or,and_false,exists_false] at mem
  · next r => exact r

end Exec

open Exec in
/-- Everything about the paths that is computed, for the code as `c` sees it. -/
def Package.covers (P : Package) (N : Needs) (c : Code) (fuel : Nat) (parts : List Part) : Bool :=
  P.sane && P.spec.receive.all (fun m => m.inputs.isEmpty && m.outputs.isEmpty) && decide (parts.length = (ways P.spec).length) &&
  ((ways P.spec).zip parts).all fun (w,part) => w.holds P N c fuel part

open Exec in
theorem Exec.Tabled.proved {P : Package} {w : Way} {l : Leaf} {L : Lowered} (sane : P.sane = true)
    (bare : P.spec.receive.all (fun m => m.inputs.isEmpty && m.outputs.isEmpty) = true) (mem : w ∈ ways P.spec)
    (route : ∀ f ∈ w.route P.spec, f ∈ l.state.path) (low : l.lowers P P.room L = true) (cond : Tabled P w l L) :
    l.Proved P (w.doors P) := by
  unfold Tabled at cond
  unfold Leaf.Proved
  cases owed : l.owed with
  | some g =>
    rw [owed] at cond
    cases g with
    | window =>
      dsimp only at cond ⊢
      generalize w = w at cond route mem
      cases w with
      | brief | unknown => exact cond.elim
      | method m =>
        intro H; exact l.shows_method sane (way_method mem) (Leaf.lowers_is low) owed route cond
      | receive m =>
        have mm := way_receive mem
        rw [mm] at bare
        simp only [Option.all_some,Bool.and_eq_true,List.isEmpty_iff] at bare
        intro H; exact l.shows_receive sane mm bare.1 (Leaf.lowers_is low) owed
          (fun σ h => way_plain (.inl rfl) fun x m => h x (route x m)) cond
      | other m =>
        have mm := rest_receive (way_other mem)
        rw [mm] at bare
        simp only [Option.all_some,Bool.and_eq_true,List.isEmpty_iff] at bare
        intro H; exact l.shows_receive sane mm bare.1 (Leaf.lowers_is low) owed
          (fun σ h => way_plain (.inr ⟨rfl,way_other mem⟩) fun x m => h x (route x m)) cond
    | start | round | bounds =>
      intro H; exact l.owes_of sane (Leaf.lowers_is low) owed (by unfold Leaf.loops; rw [owed]) cond
  | none =>
  rw [owed] at cond
  dsimp only at cond ⊢
  cases w with
  | brief =>
    intro H; exact l.fine_other (w := .brief) (way_closed mem (.inl rfl)) (.inr rfl) route cond
  | unknown =>
    intro H; exact l.fine_other (w := .unknown) (way_closed mem (.inr rfl)) (.inl rfl) route cond
  | method m =>
    intro H; exact l.fine_method sane (way_method mem) (Leaf.lowers_is low) owed route cond
  | receive m =>
    have mm := way_receive mem
    rw [mm] at bare
    simp only [Option.all_some,Bool.and_eq_true,List.isEmpty_iff] at bare
    intro H; exact l.fine_receive sane mm bare.1 bare.2 (Leaf.lowers_is low) owed
      (fun σ h => way_plain (.inl rfl) fun x m => h x (route x m)) cond
  | other m =>
    have mm := rest_receive (way_other mem)
    rw [mm] at bare
    simp only [Option.all_some,Bool.and_eq_true,List.isEmpty_iff] at bare
    intro H; exact l.fine_receive sane mm bare.1 bare.2 (Leaf.lowers_is low) owed
      (fun σ h => way_plain (.inr ⟨rfl,way_other mem⟩) fun x m => h x (route x m)) cond

open Exec in
/-- One way into the code. -/
theorem Exec.Way.holds_sound {P : Package} {N : Needs} {c : Code} {fuel : Nat} {w : Way} {part : Part} (sane : P.sane = true)
    (bare : P.spec.receive.all (fun m => m.inputs.isEmpty && m.outputs.isEmpty) = true) (mem : w ∈ ways P.spec)
    (here : w.holds P N c fuel part = true) (asks : ∀ y ∈ part, Condition P w y.1 y.2) :
    exec c fuel (Route.start (w.begin P N)) = .ok (part.map (·.1)) ∧
      (∀ l ∈ part.map (·.1), l.Void ∨ l.state.need ≤ w.claim P) ∧
      ∀ x ∈ part, match x.2 with
        | .closed => x.1.held P (w.doors P) = true
        | .void => x.1.Void
        | .table _ | .barred _ | .fitted .. => x.1.Proved P (w.doors P) := by
  simp only [Way.holds,P.wide_is,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at here
  obtain ⟨run,leaves⟩ := here
  split at run
  · next ls eq =>
    simp only [decide_eq_true_eq] at run
    subst run
    have bound (x) (my : x ∈ part) : x.1.Void ∨ x.1.state.need ≤ w.claim P := by
      obtain ⟨l,b⟩ := x
      have rest := (leaves _ my).2
      have cond := asks _ my
      match b, rest, cond with
      | .closed, rest, _ =>
        rw [Bool.and_eq_true,decide_eq_true_eq] at rest
        exact .inr rest.2
      | .void, _, cond => exact .inl cond
      | .table L, rest, _ | .barred L, rest, _ =>
        rw [Bool.and_eq_true,decide_eq_true_eq] at rest
        exact .inr rest.1
      | .fitted .., rest, _ =>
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
      | .barred L, rest, cond =>
        rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at rest
        exact l.barred sane (rest.2 ▸ cond)
      | .table L, rest, cond =>
        rw [Bool.and_eq_true,decide_eq_true_eq] at rest
        obtain ⟨need,low⟩ := rest
        exact cond.proved sane bare mem route low
      | .fitted fs K L, rest, cond =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at rest
        have cond : Tabled P w (l.owing fs) K ∧ Tabled P w (l.knowing fs) L := cond
        exact Leaf.proved_knowing (Tabled.proved (l := l.owing fs) sane bare mem route rest.2.1 cond.1)
          (Tabled.proved (l := l.knowing fs) sane bare mem (fun f m => List.mem_append_right _ (route f m)) rest.2.2 cond.2)
  · cases run

open Exec in
theorem Package.covers_sound {P : Package} {N : Needs} {c : Code} {fuel : Nat} {parts : List Part}
    (ok : P.covers N c fuel parts = true)
    (all : ∀ x ∈ (ways P.spec).zip parts, ∀ y ∈ x.2, Condition P x.1 y.1 y.2) :
    ∀ w ∈ ways P.spec, ∃ part, (w,part) ∈ (ways P.spec).zip parts ∧ exec c fuel (Route.start (w.begin P N)) = .ok (part.map (·.1)) ∧
      (∀ l ∈ part.map (·.1), l.Void ∨ l.state.need ≤ w.claim P) ∧
      ∀ x ∈ part, match x.2 with
        | .closed => x.1.held P (w.doors P) = true
        | .void => x.1.Void
        | .table _ | .barred _ | .fitted .. => x.1.Proved P (w.doors P) := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨sane,bare⟩,len⟩,each⟩ := ok
  intro w mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have pair : ((ways P.spec)[i],parts[i]'(len ▸ lt)) ∈ (ways P.spec).zip parts := by
    refine List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip]; omega,?_⟩
    rw [List.getElem_zip]
  exact ⟨_,pair,Exec.Way.holds_sound sane bare mem (List.all_eq_true.mp each _ pair) (all _ pair)⟩

open Exec in
/-- A path without calls does what the specification says, whatever its basis is. -/
private theorem alone_good {P : Package} {doors : List Nat} {x : Leaf × Basis} (free : P.guard = none) (own : P.libraries = [])
    (any : P.limits = []) (owes : P.spec.owes = none) (simple : ((x.1.plain = true ∧ x.1.state.sent = []) ∧ x.1.owed = none) ∧ (!x.1.looks) = true)
    (fine : match x.2 with
      | .closed => x.1.held P doors = true
      | .void => x.1.Void
      | .table _ | .barred _ | .fitted .. => x.1.Proved P doors) : x.1.Good P := by
  obtain ⟨⟨⟨plain,alone⟩,ends⟩,blind⟩ := simple
  have proved (this : x.1.Proved P doors) : x.1.Good P := by
    unfold Leaf.Proved at this
    rw [ends] at this
    unfold Leaf.plain at plain
    simp only [Bool.and_eq_true,decide_eq_true_eq] at plain
    intro H; exact Leaf.Fine.good this free own any owes alone plain.1.1 (by simpa using blind)
  split at fine
  · unfold Leaf.held at fine; rw [free] at fine; contradiction
  · intro H σ s h; exact (fine σ h.wf h.path).elim
  all_goals exact fun {_} => proved fine

open Exec in
/-- The computed part of a contract that calls nobody. -/
def Package.check (P : Package) (fuel : Nat) (parts : List Part) : Bool :=
  P.covers [] P.text fuel parts && decide (P.runtime.length < modulus) &&
  P.guard.isNone && P.libraries.isEmpty && P.limits.isEmpty && P.spec.owes.isNone && parts.all (·.all fun (l,_) => l.plain && l.state.sent.isEmpty && l.owed.isNone && !l.looks)

open Exec in
theorem Package.check_sound {P : Package} {fuel : Nat} {parts : List Part}
    (ok : P.check fuel parts = true)
    (all : ∀ x ∈ (ways P.spec).zip parts, ∀ y ∈ x.2, Condition P x.1 y.1 y.2) : P.Runtime := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,List.all_eq_true,
    List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨ok,size⟩,free⟩,own⟩,any⟩,owes⟩,simple⟩ := ok
  have complete : P.housed = true := by
    simp only [covers,sane,Bool.and_eq_true] at ok
    exact ok.1.1.1.1.2
  refine ⟨size,complete,owes,fun w mem => ?_⟩
  obtain ⟨part,my,run,bound,fine⟩ := covers_sound ok all w mem
  have simple := simple part (List.of_mem_zip my).2
  refine ⟨fuel,_,run,fun l m => ?_,bound,fun l m => ?_⟩
  all_goals obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  · exact (simple x mx).1.1.1
  · exact alone_good free own any owes (simple x mx) (fine _ mx)

open Exec in
/-- The computed part for one method, when nothing is said about other calldata. -/
def Package.checkOne (P : Package) (m : Spec.Method) (fuel : Nat) (part : Part) : Bool :=
  P.sane && P.spec.receive.isNone && decide (P.spec.methods = [m]) && decide (P.runtime.length < modulus) && P.guard.isNone && P.libraries.isEmpty && P.limits.isEmpty &&
    P.spec.owes.isNone && (Way.method m).holds P [] P.text fuel part &&
    part.all fun (l,_) => l.plain && l.state.sent.isEmpty && l.owed.isNone && !l.looks

open Exec in
theorem Package.checkOne_sound {P : Package} {m : Spec.Method} {fuel : Nat} {part : Part} (ok : P.checkOne m fuel part = true)
    (all : ∀ y ∈ part, Condition P (.method m) y.1 y.2) :
    P.runtime.length < modulus ∧ P.spec.methods = [m] ∧ P.spec.receive = none ∧ P.housed = true ∧
      ∃ n ls, exec P.text n ((Way.method m).begin P []).start = .ok ls ∧ (∀ l ∈ ls, l.plain = true) ∧
        (∀ l ∈ ls, l.Void ∨ l.state.need ≤ (Way.method m).claim P) ∧ ∀ l ∈ ls, l.Good P := by
  simp only [checkOne,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,List.all_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨sane,bare⟩,only⟩,size⟩,free⟩,own⟩,any⟩,owes⟩,here⟩,simple⟩ := ok
  have mem : Way.method m ∈ ways P.spec := method_way (by rw [only]; exact List.mem_singleton_self _)
  obtain ⟨run,bound,fine⟩ := Way.holds_sound sane (by rw [bare]; rfl) mem here all
  have complete : P.housed = true := by
    simp only [Package.sane,Bool.and_eq_true] at sane
    exact sane.1.2
  refine ⟨size,only,bare,complete,fuel,_,run,fun l m => ?_,bound,fun l m => ?_⟩
  all_goals obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  · exact (simple x mx).1.1.1
  · exact alone_good free own any owes (simple x mx) (fine _ mx)

end Hence.Core
