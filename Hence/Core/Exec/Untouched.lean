import Hence.Core.Exec.Frames
import Hence.Core.Spec.Fixed
import Hence.Core.Spec.Reverts

/-! A table that no method writes keeps its entries. This is read off the text of the methods. -/
namespace Hence.Core.Spec
variable {p : Core.Spec} {c : Ctx} {T : String} {s₀ : State}

private structure Spared (T : String) (s₀ : State) (f : Frame) : Prop where
  state : f.state T = s₀ T
  updates : ∀ u ∈ f.updates, u.table ≠ T

private theorem deltas_still {us : List Update} (h : ∀ u ∈ us, u.table ≠ T) (ks : List Nat) : deltas us T ks = [] := by
  unfold deltas
  rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
  intro u m
  simp only [Bool.and_eq_true,beq_iff_eq,not_and]
  exact fun e => absurd e (h u m)

private theorem commit_still {first : Bool} {s t : State} {us : List Update} (h : ∀ u ∈ us, u.table ≠ T)
    (ok : commit p first s us = .ok t) : t T = s T := by
  have of (sol : Solution p first us s t) : t T = s T := by
    funext ks
    have := sol.1 T ks
    rw [deltas_still h] at this
    simpa [solved,result,assigned,debits,credits] using this
  unfold commit at ok
  split at ok
  · cases ok; rfl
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

private theorem step_still {first : Bool} {f : Frame} {next : Frame → Flow} (st : Step)
    (spares : ∀ w ∈ st.writes, w.1 ≠ T)
    (ok : ∀ g, Spared T s₀ g → (next g).Ends (fun t => t T = s₀ T)) (v : Spared T s₀ f) :
    (st.run p first c f next).Ends (fun t => t T = s₀ T) := by
  cases st with
  | write t keys change =>
    rw [Step.run]
    split
    · refine ok _ ⟨v.state,fun u m => ?_⟩
      rcases List.mem_append.mp m with m | m
      · exact v.updates u m
      · cases List.mem_singleton.mp m
        exact spares _ List.mem_cons_self
    · trivial
  | call target sig es value trust during why =>
    rw [Step.run]
    dsimp only
    split
    · split
      · trivial
      split
      · intro s a _
        dsimp only
        cases a with
        | failed => trivial
        | returned rs =>
          dsimp only
          split
          · exact ok _ ⟨v.state,v.updates⟩
          · trivial
      · split
        · next t e =>
          intro s a w
          have w := w.resolve_left (by nofun)
          dsimp only
          cases a with
          | failed => trivial
          | returned rs =>
            dsimp only
            split
            · exact ok _ ⟨w,fun _ m => absurd m List.not_mem_nil⟩
            · trivial
        · trivial
        · trivial
    · trivial
  | send target value during why =>
    rw [Step.run]
    dsimp only
    split
    · split
      · trivial
      split
      · intro s a _
        cases a with
        | failed => trivial
        | returned _ => exact ok _ v
      · split
        · intro s a w
          have w := w.resolve_left (by nofun)
          cases a with
          | failed => trivial
          | returned _ => exact ok _ ⟨w,fun _ m => absurd m List.not_mem_nil⟩
        · trivial
        · trivial
    · trivial
  | bind | choose | require | emit | create =>
    rw [Step.run]
    try dsimp only
    repeat' first
      | trivial
      | exact ok _ v
      | exact ok _ ⟨v.state,v.updates⟩
      | (intro s a w; dsimp only)
      | split

private theorem body_still {first : Bool} (body : Body) : ∀ {f : Frame} {back : List Nat → Frame → Flow}
    {next : Frame → Flow}, (∀ w ∈ body.writes, w.1 ≠ T) → (∀ vs g, Spared T s₀ g → (back vs g).Ends (fun t => t T = s₀ T)) →
    (∀ g, Spared T s₀ g → (next g).Ends (fun t => t T = s₀ T)) → Spared T s₀ f →
    (body.run p first c f back next).Ends (fun t => t T = s₀ T) := by
  induction body with
  | stop => intro f back next _ _ hn v; exact hn _ v
  | ret es =>
    intro f back next _ hb _ v
    rw [Body.run]
    split
    · exact hb _ _ v
    · trivial
  | step _ _ st rest ih =>
    intro f back next ws hb hn v
    rw [Body.run]
    exact step_still st (fun w m => ws w (List.mem_append_left _ m))
      (fun g w => ih (fun w m => ws w (List.mem_append_right _ m)) hb hn w) v
  | branch _ test yes no rest iy ino ir =>
    intro f back next ws hb hn v
    have after (g : Frame) (w : Spared T s₀ g) := ir (fun w m => ws w (List.mem_append_right _ m)) hb hn
      (f := {g with env := f.env}) ⟨w.state,w.updates⟩
    rw [Body.run]
    split
    · trivial
    · exact ino (fun w m => ws w (List.mem_append_left _ (List.mem_append_right _ m))) hb after v
    · exact iy (fun w m => ws w (List.mem_append_left _ (List.mem_append_left _ m))) hb after v
  | inline _ _ _ args body rest ib ir =>
    intro f back next ws hb hn v
    rw [Body.run]
    split
    · trivial
    · next vs _ =>
      have after (vs : List Nat) (g : Frame) (w : Spared T s₀ g) := ir (fun w m => ws w (List.mem_append_right _ m)) hb hn
        (f := {g with env := f.env ++ vs}) ⟨w.state,w.updates⟩
      exact ib (fun w m => ws w (List.mem_append_left _ m)) after (after []) (f := {f with env := vs}) ⟨v.state,v.updates⟩

private theorem flow_still {m : Method} {s : State} {args : List Nat} (spares : m.body.spares T = true) :
    (m.flow p false s c args).Ends (fun t => t T = s T) := by
  have ws : ∀ w ∈ m.body.writes, w.1 ≠ T := fun w h => bne_iff_ne.mp (List.all_eq_true.mp spares w h)
  have ends_ (vs : List Nat) (f : Frame) (v : Spared T s f) : (finish p false m.outputs vs f).Ends (fun t => t T = s T) := by
    unfold finish
    split
    · trivial
    split
    · next e => exact (commit_still v.updates e).trans v.state
    · trivial
    · trivial
  unfold Method.flow
  split
  · trivial
  split
  · trivial
  exact body_still m.body ws ends_ (ends_ []) ⟨rfl,fun _ m => absurd m List.not_mem_nil⟩

/-- Nothing but the constructor writes the table. -/
def spares (p : Core.Spec) (T : String) : Bool :=
  p.methods.all (·.body.spares T) && p.receive.all (·.body.spares T)

theorem enter_still {s : State} {i : Input} (ok : spares p T = true) : (p.enter s c i).Ends (fun t => t T = s T) := by
  rw [spares,Bool.and_eq_true,List.all_eq_true] at ok
  unfold Spec.enter
  split
  · trivial
  · split
    · next m e => exact flow_still (by have := ok.2; rw [e] at this; exact this)
    · trivial
  · split
    · next m e => exact flow_still (ok.1 m (List.mem_of_find?_eq_some e))
    · trivial

end Hence.Core.Spec
