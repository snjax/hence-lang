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

/-- Nothing in the body writes the table. -/
def Body.spares (T : String) (b : Body) : Bool := b.writes.all (·.1 != T)

end Spec

/-- No method writes the table, and neither does `receive`. The constructor may write it. -/
def Spec.fixed (p : Spec) (T : String) : Bool :=
  p.methods.all (·.body.spares T) && p.receive.all (·.body.spares T)

namespace Spec
variable {p : Core.Spec} {first : Bool} {c : Ctx} {f : Frame} {T : String} {I : State → Prop}

private def Clean (T : String) (us : List Update) : Prop := ∀ u ∈ us, u.table ≠ T

private theorem commit_same {s t : State} {us : List Update} (clean : Clean T us)
    (ok : commit p first s us = .ok t) : Same T s t := by
  rcases commit_change ok with ⟨rfl,_⟩ | ⟨_,_,sol,_⟩
  · exact fun _ => rfl
  · exact fun ks => sol.1.still (xs := []) (fun u m e => absurd e (clean u m)) ks List.not_mem_nil

/-- What the rest of an entry does from a frame on. -/
private abbrev Goes (T : String) (I : State → Prop) (next : Frame → Flow) : Prop :=
  ∀ g : Frame, Clean T g.updates → I g.state → (next g).Keeps I (Same T) g.state

private theorem step_same (back : ∀ s t, I s → Same T s t → I t) {st : Step} (spares : st.writes.all (·.1 != T) = true)
    {next : Frame → Flow} (go : Goes T I next) : Goes T I fun f => st.run p first c f next := by
  intro f clean good
  cases st with
  | bind e => dsimp only [Step.run]; split; · exact go _ clean good
              · trivial
  | choose k test =>
    dsimp only [Step.run]; split
    · exact go _ clean good
    · split <;> trivial
  | require test why => dsimp only [Step.run]; split; · trivial
                        · trivial
                        · exact go _ clean good
  | write table keys change =>
    dsimp only [Step.run]; split
    · refine go _ (fun u m => ?_) good
      rcases List.mem_append.mp m with m | m
      · exact clean u m
      · cases List.mem_singleton.mp m
        simpa [Step.writes] using spares
    · trivial
  | emit event es =>
    dsimp only [Step.run]; split
    · split
      · exact go _ clean good
      · trivial
    · trivial
  | call target sig es value trust during =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · split
        · intro t r _
          cases r with
          | failed => trivial
          | returned rs => dsimp only; split; · exact go _ clean good
                           · trivial
        · split
          · next ok =>
            have same := commit_same clean ok
            refine ⟨back _ _ good same,same,fun t r kept _ => ?_⟩
            cases r with
            | failed => trivial
            | returned rs => dsimp only; split; · exact go _ (fun _ m => absurd m List.not_mem_nil) kept
                             · trivial
          · trivial
          · trivial
    · trivial
  | send target value =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · intro t r _
        cases r with
        | failed => trivial
        | returned _ => exact go _ clean good
    · trivial
  | create name inputs es value =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · intro t r _
        dsimp only
        split
        · split
          · exact go _ clean good
          · trivial
        · trivial
    · trivial

private theorem body_same (back_ : ∀ s t, I s → Same T s t → I t) (b : Body) (spares : b.spares T = true) :
    ∀ {back : List Nat → Frame → Flow} {next : Frame → Flow}, (∀ vs, Goes T I (back vs)) → Goes T I next →
      Goes T I fun f => b.run p first c f back next := by
  induction b with
  | stop => exact fun _ go => go
  | ret es =>
    intro back next ret _ f clean good
    dsimp only [Body.run]; split
    · exact ret _ f clean good
    · trivial
  | step line names st rest ih =>
    intro back next ret go
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at spares ih
    exact step_same back_ spares.1 (ih spares.2 ret go)
  | branch line test yes no rest iy in_ ir =>
    intro back next ret go f clean good
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at spares iy in_ ir
    have join : Goes T I fun g => rest.run p first c {g with env := f.env} back next :=
      fun g clean good => ir spares.2 ret go {g with env := f.env} clean good
    dsimp only [Body.run]; split
    · trivial
    · exact in_ spares.1.2 ret join f clean good
    · exact iy spares.1.1 ret join f clean good
  | inline line name names args body rest ib ir =>
    intro back next ret go f clean good
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at spares ib ir
    have after (vs : List Nat) : Goes T I fun g => rest.run p first c {g with env := f.env ++ vs} back next :=
      fun g clean good => ir spares.2 ret go {g with env := f.env ++ vs} clean good
    dsimp only [Body.run]; split
    · trivial
    · next vs _ => exact ib spares.1 after (after []) {f with env := vs} clean good

private theorem finish_same (back : ∀ s t, I s → Same T s t → I t) (outs : List Slot) (vs : List Nat) :
    Goes T I (finish p first outs vs) := by
  intro f clean good
  unfold finish; split
  · trivial
  · split
    · next ok => have same := commit_same clean ok; exact ⟨back _ _ good same,same⟩
    · trivial
    · trivial

theorem Method.same (back : ∀ s t, I s → Same T s t → I t) {m : Method} (spares : m.body.spares T = true) {s : State}
    (good : I s) (args : List Nat) : (m.flow p first s c args).Keeps I (Same T) s := by
  unfold Method.flow; split
  · trivial
  · split
    · trivial
    · exact body_same back m.body spares (finish_same back m.outputs) (finish_same back m.outputs []) {state := s, env := args}
        (fun _ m => absurd m List.not_mem_nil) good

end Spec

/-- An entry never changes a fixed table. This covers every change that it makes before a call with
    a window and at its end. `I` can be any statement about this table alone: if the state has it at
    the start, and others keep it during a window, then it holds after every change. -/
theorem Spec.fixed_enter {p : Spec} {T : String} (h : p.fixed T = true) {I : Spec.State → Prop}
    (back : ∀ s t, I s → Spec.Same T s t → I t) {s : Spec.State} (good : I s) (c : Spec.Ctx) (i : Spec.Input) :
    (p.enter s c i).Keeps I (Spec.Same T) s := by
  simp only [Spec.fixed,Bool.and_eq_true,List.all_eq_true] at h
  cases i with
  | invalid => trivial
  | plain =>
    unfold Spec.enter; dsimp only; split
    · next m e => exact Spec.Method.same back (by have := h.2; rw [e] at this; exact this) good []
    · trivial
  | method sig args =>
    unfold Spec.enter; dsimp only; split
    · next m e => exact Spec.Method.same back (h.1 m (List.mem_of_find?_eq_some e)) good args
    · trivial

/-- The special case of an entry that ends without a call. -/
theorem Spec.fixed_done {p : Spec} {T : String} (h : p.fixed T = true) {s : Spec.State} {c : Spec.Ctx} {i : Spec.Input}
    {r : Spec.Outcome} (e : p.enter s c i = .done r) (ks : List Nat) : r.state T ks = s T ks := by
  have := Spec.fixed_enter h (I := fun _ => True) (fun _ _ _ _ => trivial) (s := s) trivial c i
  rw [e] at this
  exact this.2 ks

end Hence.Core
