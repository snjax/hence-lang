import Hence.Core.Spec.Meaning

/-! A transition of a specification ends in a valid state. -/
namespace Hence.Core.Spec

variable {p : Core.Spec} {s : State} {c : Ctx} {r : Outcome}

theorem commit_valid {first : Bool} {us : List Update} {t : State} (h : commit p first s us = .ok t)
    (v : first = true ∨ Valid p s) : Valid p t := by
  unfold commit at h
  split at h
  · next still => cases h; exact v.resolve_left fun e => by rw [e] at still; cases still.2
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · split at h
    · next e => cases h; exact e.choose_spec.1.2.1
    · split at h <;> contradiction
  · dsimp only at h
    split at h
    · contradiction
    split at h
    · next sol => cases h; exact sol.2.1
    · contradiction

theorem finish_valid {first : Bool} {outs : List Slot} {vs : List Nat} {f : Frame}
    (v : first = true ∨ Valid p f.state) (h : finish p first outs vs f = .done r) : Valid p r.state := by
  unfold finish at h
  split at h
  · contradiction
  split at h
  · next e => cases h; exact commit_valid e v
  · contradiction
  · contradiction

theorem step_done {first : Bool} {f : Frame} {next : Frame → Flow} (st : Step)
    (ok : ∀ g, g.state = f.state → next g = .done r → Valid p r.state)
    (h : st.run p first c f next = .done r) : Valid p r.state := by
  cases st <;> unfold Step.run at h <;> dsimp only at h
  all_goals
    repeat' first
      | contradiction
      | exact ok _ (by rfl) h
      | split at h

theorem body_valid {first : Bool} (body : Body) : ∀ {f : Frame} {back : List Nat → Frame → Flow}
    {next : Frame → Flow}, (∀ vs g, g.state = f.state → back vs g = .done r → Valid p r.state) →
    (∀ g, g.state = f.state → next g = .done r → Valid p r.state) →
    body.run p first c f back next = .done r → Valid p r.state := by
  induction body with
  | stop => intro f back next _ hn h; exact hn _ rfl h
  | ret es =>
    intro f back next hb _ h
    rw [Body.run] at h
    split at h
    · exact hb _ _ rfl h
    · contradiction
  | step _ _ st rest ih =>
    intro f back next hb hn h
    rw [Body.run] at h
    exact step_done st (fun g e k => ih (fun vs g' e' => hb vs g' (e'.trans e))
      (fun g' e' => hn g' (e'.trans e)) k) h
  | branch _ test yes no rest iy ino ir =>
    intro f back next hb hn h
    rw [Body.run] at h
    have join : ∀ g : Frame, g.state = f.state →
        rest.run p first c {g with env := f.env} back next = .done r → Valid p r.state :=
      fun g e k => ir (f := {g with env := f.env}) (fun vs g' e' => hb vs g' (e'.trans e))
        (fun g' e' => hn g' (e'.trans e)) k
    split at h
    · contradiction
    · exact ino hb join h
    · exact iy hb join h
  | inline _ _ _ args body rest ib ir =>
    intro f back next hb hn h
    rw [Body.run] at h
    have after : ∀ vs (g : Frame), g.state = f.state →
        rest.run p first c {g with env := f.env ++ vs} back next = .done r → Valid p r.state :=
      fun vs g e k => ir (f := {g with env := f.env ++ vs}) (fun vs g' e' => hb vs g' (e'.trans e))
        (fun g' e' => hn g' (e'.trans e)) k
    split at h
    · contradiction
    · exact ib (f := {f with env := _}) (by exact after) (by exact after []) h

theorem flow_valid {first : Bool} {m : Method} {args : List Nat}
    (v : first = true ∨ Valid p s) (h : m.flow p first s c args = .done r) : Valid p r.state := by
  unfold Method.flow at h
  split at h
  · contradiction
  split at h
  · contradiction
  exact body_valid m.body (fun vs g e k => finish_valid (e ▸ v) k)
    (fun g e k => finish_valid (e ▸ v) k) h

end Spec

theorem Spec.enter_valid {p : Core.Spec} {s : Spec.State} {c : Spec.Ctx} {i : Spec.Input}
    {r : Spec.Outcome} (v : Spec.Valid p s) (h : p.enter s c i = .done r) : Spec.Valid p r.state := by
  unfold Spec.enter at h
  split at h
  · contradiction
  · split at h
    · exact Spec.flow_valid (.inr v) h
    · contradiction
  · split at h
    · exact Spec.flow_valid (.inr v) h
    · contradiction

/-- A constructor ends in a valid state although it starts from nothing. -/
theorem Spec.create_valid {p : Core.Spec} {c : Spec.Ctx} {args : List Nat} {r : Spec.Outcome}
    (h : p.create c args = .done r) : Spec.Valid p r.state := Spec.flow_valid (.inl rfl) h

end Hence.Core
