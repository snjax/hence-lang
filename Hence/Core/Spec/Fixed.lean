import Hence.Core.Spec.Property

/-!
Fields that keep their value after the creation. The check only reads which tables the methods
write. An invariant cannot change such a table either, because a commit changes nothing but the
places of its updates.
-/
namespace Hence.Core
namespace Spec

/-- Both states have the same table `T`. -/
def Same (T : String) (s t : State) : Prop := ∀ ks, t T ks = s T ks

theorem Same.trans {T : String} {s t u : State} (a : Same T s t) (b : Same T t u) : Same T s u := fun ks => (b ks).trans (a ks)

/-- Every state that the flow commits has the table `T` of the state before, whatever the answers are.
    During a call with a window others may change the state. -/
def Flow.Leaves (T : String) : Flow → State → Prop
  | .done r, s => Same T s r.state
  | .fail _, _ | .stuck, _ => True
  | .call _ none k, s => ∀ t a, (k t a).Leaves T s
  | .call _ (some w) k, s => Same T s w.state ∧ ∀ t a, (k t a).Leaves T t

/-- `I` can be any statement about this table alone. -/
theorem Flow.Leaves.keeps {T : String} {I : State → Prop} (back : ∀ s t, I s → Same T s t → I t) :
    ∀ {f : Flow} {s : State}, f.Leaves T s → I s → f.Keeps I (Same T) s
  | .done _, _, h, good => ⟨back _ _ good h,h⟩
  | .fail _, _, _, _ | .stuck, _, _, _ => trivial
  | .call _ none _, _, h, good => fun t a _ => (h t a).keeps back good
  | .call _ (some _) _, _, h, good => ⟨back _ _ good h.1,h.1,fun t a kept _ => (h.2 t a).keeps back kept⟩

/-- Nothing in the body writes the table. -/
def Body.spares (T : String) (b : Body) : Bool := b.writes.all (·.1 != T)

end Spec

/-- No method writes the table, and neither does `receive`. The constructor may write it. -/
def Spec.fixed (p : Spec) (T : String) : Bool :=
  p.methods.all (·.body.spares T) && p.receive.all (·.body.spares T)

namespace Spec
variable {p : Core.Spec} {first : Bool} {c : Ctx} {f : Frame} {T : String}

private def Clean (T : String) (us : List Update) : Prop := ∀ u ∈ us, u.table ≠ T

private theorem commit_same {s t : State} {us : List Update} (clean : Clean T us)
    (ok : commit p first s us = .ok t) : Same T s t := by
  rcases commit_change ok with ⟨rfl,_⟩ | ⟨_,_,sol,_⟩
  · exact fun _ => rfl
  · exact fun ks => sol.1.still (xs := []) (fun u m e => absurd e (clean u m)) ks List.not_mem_nil

/-- What the rest of an entry does from a frame on. -/
private abbrev Goes (T : String) (next : Frame → Flow) : Prop :=
  ∀ g : Frame, Clean T g.updates → (next g).Leaves T g.state

private theorem step_same {st : Step} (spares : st.writes.all (·.1 != T) = true)
    {next : Frame → Flow} (go : Goes T next) : Goes T fun f => st.run p first c f next := by
  intro f clean
  cases st with
  | bind e => dsimp only [Step.run]; split; · exact go _ clean
              · trivial
  | choose k test =>
    dsimp only [Step.run]; split
    · exact go _ clean
    · split <;> trivial
  | require test why => dsimp only [Step.run]; split; · trivial
                        · trivial
                        · exact go _ clean
  | write table keys change =>
    dsimp only [Step.run]; split
    · refine go _ (fun u m => ?_)
      rcases List.mem_append.mp m with m | m
      · exact clean u m
      · cases List.mem_singleton.mp m
        simpa [Step.writes] using spares
    · trivial
  | emit event es =>
    dsimp only [Step.run]; split
    · split
      · exact go _ clean
      · trivial
    · trivial
  | call target sig es value trust during =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · split
        · intro t r
          cases r with
          | failed => trivial
          | returned rs => dsimp only; split; · exact go _ clean
                           · trivial
        · split
          · next ok =>
            refine ⟨commit_same clean ok,fun t r => ?_⟩
            cases r with
            | failed => trivial
            | returned rs => dsimp only; split; · exact go _ (fun _ m => absurd m List.not_mem_nil)
                             · trivial
          · trivial
          · trivial
    · trivial
  | send target value =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · intro t r
        cases r with
        | failed => trivial
        | returned _ => exact go _ clean
    · trivial
  | create name inputs es value =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · intro t r
        dsimp only
        split
        · split
          · exact go _ clean
          · trivial
        · trivial
    · trivial

private theorem body_same (b : Body) (spares : b.spares T = true) :
    ∀ {back : List Nat → Frame → Flow} {next : Frame → Flow}, (∀ vs, Goes T (back vs)) → Goes T next →
      Goes T fun f => b.run p first c f back next := by
  induction b with
  | stop => exact fun _ go => go
  | ret es =>
    intro back next ret _ f clean
    dsimp only [Body.run]; split
    · exact ret _ f clean
    · trivial
  | step line names st rest ih =>
    intro back next ret go
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at spares ih
    exact step_same spares.1 (ih spares.2 ret go)
  | branch line test yes no rest iy in_ ir =>
    intro back next ret go f clean
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at spares iy in_ ir
    have join : Goes T fun g => rest.run p first c {g with env := f.env} back next :=
      fun g clean => ir spares.2 ret go {g with env := f.env} clean
    dsimp only [Body.run]; split
    · trivial
    · exact in_ spares.1.2 ret join f clean
    · exact iy spares.1.1 ret join f clean
  | inline line name names args body rest ib ir =>
    intro back next ret go f clean
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at spares ib ir
    have after (vs : List Nat) : Goes T fun g => rest.run p first c {g with env := f.env ++ vs} back next :=
      fun g clean => ir spares.2 ret go {g with env := f.env ++ vs} clean
    dsimp only [Body.run]; split
    · trivial
    · next vs _ => exact ib spares.1 after (after []) {f with env := vs} clean

private theorem finish_same (outs : List Slot) (vs : List Nat) :
    Goes T (finish p first outs vs) := by
  intro f clean
  unfold finish; split
  · trivial
  · split
    · next ok => exact commit_same clean ok
    · trivial
    · trivial

theorem Method.same {m : Method} (spares : m.body.spares T = true) (s : State) (args : List Nat) :
    (m.flow p first s c args).Leaves T s := by
  unfold Method.flow; split
  · trivial
  · split
    · trivial
    · exact body_same m.body spares (finish_same m.outputs) (finish_same m.outputs []) {state := s, env := args}
        (fun _ m => absurd m List.not_mem_nil)

end Spec

/-- An entry never changes a fixed table, neither before a call with a window nor at its end. -/
theorem Spec.fixed_leaves {p : Spec} {T : String} (h : p.fixed T = true) (s : Spec.State) (c : Spec.Ctx) (i : Spec.Input) :
    (p.enter s c i).Leaves T s := by
  simp only [Spec.fixed,Bool.and_eq_true,List.all_eq_true] at h
  cases i with
  | invalid => trivial
  | plain =>
    unfold Spec.enter; dsimp only; split
    · next m e => exact Spec.Method.same (by have := h.2; rw [e] at this; exact this) s []
    · trivial
  | method sig args =>
    unfold Spec.enter; dsimp only; split
    · next m e => exact Spec.Method.same (h.1 m (List.mem_of_find?_eq_some e)) s args
    · trivial

/-- `I` can be any statement about this table alone: if the state has it at the start, and others keep
    it during a window, then it holds after every change. -/
theorem Spec.fixed_enter {p : Spec} {T : String} (h : p.fixed T = true) {I : Spec.State → Prop}
    (back : ∀ s t, I s → Spec.Same T s t → I t) {s : Spec.State} (good : I s) (c : Spec.Ctx) (i : Spec.Input) :
    (p.enter s c i).Keeps I (Spec.Same T) s := (Spec.fixed_leaves h s c i).keeps back good

/-- The special case of an entry that ends without a call. -/
theorem Spec.fixed_done {p : Spec} {T : String} (h : p.fixed T = true) {s : Spec.State} {c : Spec.Ctx} {i : Spec.Input}
    {r : Spec.Outcome} (e : p.enter s c i = .done r) (ks : List Nat) : r.state T ks = s T ks := by
  have := Spec.fixed_leaves h s c i
  rw [e] at this
  exact this ks

end Hence.Core
