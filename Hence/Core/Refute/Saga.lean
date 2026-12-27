import Hence.Core.Refute.Story
import Hence.Core.Theory.Together

/-!
A history of several contracts as data. `Saga.good` can be computed, and an accepted one is a `Together p`. Each call follows the
specification of its own contract, and what one of them asks another is there as a call of the other one.
-/
namespace Hence.Core.Refute
open Spec

/-- Calls one after the other: `who` is the number of a contract, `inner` happened while its call waited, and `rest` comes later. -/
inductive Scene where
  | nil
  | step (who : Nat) (e : Step) (inner rest : Scene)

instance : Inhabited Scene := ⟨.nil⟩
instance : Inhabited Story := ⟨⟨⟨0,0,0,0,0⟩,[],[],[],[],[],[]⟩⟩
instance : Inhabited Core.Spec := ⟨{name := "", tables := [], creation := {name := "", body := .stop}, methods := []}⟩

def Step.call (e : Step) : Call := ({toStep := e} : Entry).call

/-- `x` asks the contract `q` for the call `d` and has what the caller reads of its results. -/
def isCall (q : Core.Spec) (x : Act) (d : Call) : Bool :=
  x.request.to = some d.ctx.self ∧ x.request.paid = d.ctx.value ∧ x.request.seen q = d.input ∧ x.reply = x.request.hears (declares q d.input) d.result.values

section
variable {ι : Type} [DecidableEq ι]

def paired (p : ι → Core.Spec) : List Act → List (ι × Call) → Bool
  | [], [] => true
  | x :: xs, d :: ds => isCall (p d.1) x d.2 && paired p xs ds
  | _, _ => false

omit [DecidableEq ι] in
theorem paired_sound {p : ι → Core.Spec} : ∀ {xs : List Act} {ds : List (ι × Call)}, paired p xs ds = true → Paired p xs ds
  | [], [], _ => .nil
  | x :: xs, d :: ds, h => by
    simp only [paired,Bool.and_eq_true,isCall,decide_eq_true_eq] at h
    exact .call ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2⟩ (paired_sound h.2)
  | [], _ :: _, h | _ :: _, [], h => by cases h

def matched (p : ι → Core.Spec) (them : List Nat) (me : Nat) (c : Call) (made : List (ι × Call)) : Bool :=
  paired p (c.acts.filter fun x => x.request.to.any (them.contains ·)) (made.filter fun d => d.2.ctx.sender = me)

namespace Scene
variable (members : List ι)

/-- The calls in the order in which they ended. -/
def calls : Scene → List (ι × Call)
  | .nil => []
  | .step k e inner rest => inner.calls ++ (match members[k]? with | some i => (i,e.call) :: rest.calls | none => rest.calls)

/-- Those that were not made inside of another one. -/
def level : Scene → List (ι × Call)
  | .nil => []
  | .step k e _ rest => match members[k]? with | some i => (i,e.call) :: rest.level | none => rest.level

/-- The states after them. -/
def last : (ι → Store) → Scene → ι → Store
  | s, .nil => s
  | s, .step k e inner rest =>
    let t := inner.last s
    rest.last fun j => if members[k]? = some j then e.after else t j

def good (p : ι → Core.Spec) (me : ι → Nat) (them : List Nat) : List ι → (ι → Store) → Scene → Bool
  | _, _, .nil => true
  | busy, s, .step k e inner rest => match members[k]? with
    | none => false
    | some i => (decide (i :: busy).Nodup || shut (p i) && e.after.same (s i)) && ({toStep := e} : Entry).good (p i) (me i) (s i) &&
      (!decide (e.ctx.sender ∈ them) || busy.head?.any fun j => e.ctx.sender = me j) &&
      inner.good p me them (i :: busy) s && (inner.calls members).all (fun d => d.2.ctx.time = e.ctx.time) &&
      matched p them (me i) e.call (inner.level members) &&
      rest.good p me them busy fun j => if j = i then e.after else inner.last members s j

theorem turns {p : ι → Core.Spec} {me : ι → Nat} {them : List Nat} : ∀ {c : Scene} {busy : List ι} {s : ι → Store},
    c.good members p me them busy s = true →
      Turns p me them busy (fun i => (s i).state) (c.calls members) (c.level members) fun i => (c.last members s i).state
  | .nil, _, _, _ => .nil _
  | .step k e inner rest, busy, s, h => by
    unfold good at h
    unfold calls level last
    cases w : members[k]? with
    | none => simp [w] at h
    | some i =>
      simp only [w,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨still,fits⟩,caller⟩,meanwhile⟩,same⟩,heard⟩,after⟩ := h
      have more := turns after
      have e₁ : (fun j => (if j = i then e.after else inner.last members s j).state) =
          fun j => if j = i then e.call.result.state else (inner.last members s j).state := by
        funext j; split <;> rfl
      have e₂ : (fun j => if some i = some j then e.after else inner.last members s j) =
          fun j => if j = i then e.after else inner.last members s j := by
        funext j; simp only [Option.some.injEq,eq_comm]
      simp only [e₂]
      refine .cons i e.call (fun twice => ⟨⟨(still.resolve_left twice).1⟩,Store.same_sound (still.resolve_left twice).2⟩) (Entry.fits fits) rfl (fun m => ?_) (turns meanwhile) same (paired_sound heard) (e₁ ▸ more)
      have hd := caller.resolve_left fun no => no m
      cases b : busy.head? with
      | none => simp [b] at hd
      | some j => exact ⟨j,rfl,show e.ctx.sender = me j by simpa [b] using hd⟩

/-- The first `n` calls from outside, with all that belongs to them. -/
def take : Nat → Scene → Scene
  | 0, _ | _, .nil => .nil
  | n+1, .step k e inner rest => .step k e inner (rest.take n)
def drop : Nat → Scene → Scene
  | 0, c => c
  | _, .nil => .nil
  | n+1, .step _ _ _ rest => rest.drop n
/-- The calls from outside. -/
def outer : Scene → List Step
  | .nil => []
  | .step _ e _ rest => e :: rest.outer
/-- All calls, each one in front of those that belong to it, with the depth. -/
def all (depth : Nat := 0) : Scene → List (Nat × Nat × Step)
  | .nil => []
  | .step k e inner rest => (depth,k,e) :: inner.all (depth+1) ++ rest.all depth
def length : Scene → Nat
  | .nil => 0
  | .step _ _ _ rest => rest.length + 1

theorem cut {p : ι → Core.Spec} {me : ι → Nat} {them : List Nat} : ∀ {n : Nat} {c : Scene} {busy : List ι} {s : ι → Store},
    c.good members p me them busy s = true → (c.take n).good members p me them busy s = true ∧
      (c.drop n).good members p me them busy ((c.take n).last members s) = true ∧
      c.calls members = (c.take n).calls members ++ (c.drop n).calls members ∧
      c.last members s = (c.drop n).last members ((c.take n).last members s)
  | 0, c, _, _, h => by cases c <;> exact ⟨rfl,h,rfl,rfl⟩
  | _+1, .nil, _, _, _ => ⟨rfl,rfl,rfl,rfl⟩
  | n+1, .step k e inner rest, busy, s, h => by
    unfold good at h
    cases w : members[k]? with
    | none => simp [w] at h
    | some i =>
      simp only [w,Bool.and_eq_true] at h
      have e₂ : (fun j => if some i = some j then e.after else inner.last members s j) =
          fun j => if j = i then e.after else inner.last members s j := by
        funext j; simp only [Option.some.injEq,eq_comm]
      obtain ⟨a,b,c,d⟩ := cut (n := n) h.2
      refine ⟨?_,?_,?_,?_⟩
      · simp only [take,good,w,Bool.and_eq_true]; exact ⟨h.1,a⟩
      · simp only [take,drop,last,w,e₂]; exact b
      · simp only [take,drop,calls,w,c,List.append_assoc,List.cons_append]
      · simp only [take,drop,last,w,e₂]; exact d
end Scene
end

/-- The creations in the order of the contracts, and what happened then. -/
structure Saga where
  births : List Story
  scene : Scene
  deriving Inhabited

namespace Saga
variable {ι : Type} [DecidableEq ι] {p : ι → Core.Spec} [F : Family p]

def birth (p : ι → Core.Spec) [Family p] (t : Saga) (i : ι) : Story := {t.births.getD ((Family.members p).idxOf i) default with entries := []}
def me (p : ι → Core.Spec) [Family p] (t : Saga) (i : ι) : Nat := (t.birth p i).creator.self

/-- The time never goes back. -/
def forward (p : ι → Core.Spec) [Family p] (t : Saga) : Bool :=
  decide (((t.scene.calls (Family.members p)).map (·.2.ctx.time)).Pairwise (· ≤ ·)) &&
  (t.scene.calls (Family.members p)).all fun d => (t.birth p d.1).creator.time ≤ d.2.ctx.time

def good (p : ι → Core.Spec) [Family p] (t : Saga) : Bool :=
  (Family.members p).all (fun i => (t.birth p i).good (p i) && (Family.members p).all fun j => t.me p i != t.me p j || i = j) &&
  t.scene.good (Family.members p) p (t.me p) ((Family.members p).map (t.me p)) [] (fun i => (t.birth p i).first) && t.forward p

theorem good_birth {t : Saga} (h : t.good p = true) (i : ι) : (t.birth p i).good (p i) = true := by
  simp only [good,Bool.and_eq_true,List.all_eq_true] at h
  exact (h.1.1 i (Family.complete i)).1

/-- The first `n` calls from outside. -/
def take (t : Saga) (n : Nat) : Saga := {t with scene := t.scene.take n}
theorem good_take {t : Saga} (h : t.good p = true) (n : Nat) : (t.take n).good p = true := by
  simp only [good,Bool.and_eq_true] at h ⊢
  obtain ⟨a,_,c,_⟩ := Scene.cut (n := n) _ h.1.2
  refine ⟨⟨h.1.1,a⟩,?_⟩
  have times := h.2
  simp only [forward,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at times ⊢
  rw [c] at times
  exact ⟨(List.pairwise_append.mp (List.map_append ▸ times.1)).1,fun d m => times.2 d (List.mem_append_left _ m)⟩

def together (t : Saga) (h : t.good p = true) : Together p where
  birth i := ⟨(t.birth p i).life (good_birth h i),rfl⟩
  apart i j e := by
    simp only [good,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at h
    exact ((h.1.1 i (Family.complete i)).2 j (Family.complete j)).resolve_left fun no => no e
  calls := t.scene.calls (Family.members p)
  state i := (t.scene.last (Family.members p) (fun i => (t.birth p i).first) i).state
  turns := by
    simp only [good,Bool.and_eq_true] at h
    exact ⟨_,Scene.turns _ h.1.2⟩
  ordered := by
    simp only [good,forward,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2.1
  created := by
    simp only [good,forward,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    exact h.2.2
end Saga

/-- Two moments of one history. -/
structure Moments {ι : Type} [DecidableEq ι] (p : ι → Core.Spec) [Family p] where
  before : Together p
  after : Together p
  later : before ≤ after

def Saga.moments {ι : Type} [DecidableEq ι] {p : ι → Core.Spec} [Family p] (t : Saga) (n : Nat) (h : t.good p = true) : Moments p where
  before := (t.take n).together (good_take h n)
  after := t.together h
  later := by
    have g := h
    simp only [good,Bool.and_eq_true] at g
    obtain ⟨_,b,c,d⟩ := Scene.cut (n := n) _ g.1.2
    have turns := Scene.turns _ b
    rw [← d] at turns
    exact ⟨rfl,_,_,c,turns⟩

end Hence.Core.Refute
