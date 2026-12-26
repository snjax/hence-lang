import Hence.Core.Spec.Reverts

/-! What a method leaves alone. The check only reads which tables the text of the method writes. -/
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

/-- Nothing in the body writes the table. -/
def Body.spares (T : String) (b : Body) : Bool := b.writes.all (·.1 != T)

variable {p : Core.Spec} {first : Bool} {c : Ctx} {f : Frame} {T : String}

private def Clean (T : String) (us : List Update) : Prop := ∀ u ∈ us, u.table ≠ T

private theorem commit_same {s t : State} {us : List Update} (clean : Clean T us)
    (ok : commit p first s us = .ok t) : Same T s t := by
  have none_ (ks : List Nat) : deltas us T ks = [] := by
    unfold deltas
    rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
    intro u m
    simp only [Bool.and_eq_true,beq_iff_eq,not_and]
    exact fun e => absurd e (clean u m)
  have of (sol : Solution p first us s t) : Same T s t := fun ks => by
    have := sol.1 T ks
    rw [none_] at this
    simpa [solved,result,assigned,debits,credits] using this
  unfold commit at ok
  split at ok
  · cases ok; exact fun _ => rfl
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · split at ok
    · next e => cases ok; exact of e.choose_spec.1
    · split at ok <;> contradiction
  · dsimp only at ok
    split at ok
    · contradiction
    split at ok
    · next sol => cases ok; exact of sol
    · contradiction

/-- What the rest of an entry does from a frame on. -/
private abbrev Goes (T : String) (next : Frame → Flow) : Prop :=
  ∀ g : Frame, Clean T g.updates → (next g).Leaves T g.state

private theorem step_same {st : Step} (omits : st.writes.all (·.1 != T) = true)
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
        simpa [Step.writes] using omits
    · trivial
  | emit event es =>
    dsimp only [Step.run]; split
    · split
      · exact go _ clean
      · trivial
    · trivial
  | call target sig es value trust during why =>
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
  | send target value during why =>
    dsimp only [Step.run]; split
    · split
      · trivial
      · split
        · intro t r
          cases r with
          | failed => trivial
          | returned _ => exact go _ clean
        · split
          · next ok =>
            refine ⟨commit_same clean ok,fun t r => ?_⟩
            cases r with
            | failed => trivial
            | returned _ => exact go _ (fun _ m => absurd m List.not_mem_nil)
          · trivial
          · trivial
    · trivial
  | create name inputs es value why =>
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

private theorem body_same (b : Body) (omits : b.spares T = true) :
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
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at omits ih
    exact step_same omits.1 (ih omits.2 ret go)
  | branch line test yes no rest iy in_ ir =>
    intro back next ret go f clean
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at omits iy in_ ir
    have join : Goes T fun g => rest.run p first c {g with env := f.env} back next :=
      fun g clean => ir omits.2 ret go {g with env := f.env} clean
    dsimp only [Body.run]; split
    · trivial
    · exact in_ omits.1.2 ret join f clean
    · exact iy omits.1.1 ret join f clean
  | inline line name names args body rest ib ir =>
    intro back next ret go f clean
    simp only [Body.spares,Body.writes,List.all_append,Bool.and_eq_true] at omits ib ir
    have after (vs : List Nat) : Goes T fun g => rest.run p first c {g with env := f.env ++ vs} back next :=
      fun g clean => ir omits.2 ret go {g with env := f.env ++ vs} clean
    dsimp only [Body.run]; split
    · trivial
    · next vs _ => exact ib omits.1 after (after []) {f with env := vs} clean

private theorem finish_same (outs : List Slot) (vs : List Nat) :
    Goes T (finish p first outs vs) := by
  intro f clean
  unfold finish; split
  · trivial
  · split
    · next ok => exact commit_same clean ok
    · trivial
    · trivial

theorem Method.same {m : Method} (omits : m.body.spares T = true) (s : State) (args : List Nat) :
    (m.flow p first s c args).Leaves T s := by
  unfold Method.flow; split
  · trivial
  · split
    · trivial
    · exact body_same m.body omits (finish_same m.outputs) (finish_same m.outputs []) {state := s, env := args}
        (fun _ m => absurd m List.not_mem_nil)

end Spec
/-- No method writes the table, and neither does `receive`. The constructor may write it. -/
def Spec.fixed (p : Spec) (T : String) : Bool :=
  p.methods.all (·.body.spares T) && p.receive.all (·.body.spares T)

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

end Hence.Core
