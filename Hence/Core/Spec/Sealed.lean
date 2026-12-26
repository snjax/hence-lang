import Hence.Core.Spec.Leaves

/-!
Tables that keep their entries while some methods are open. An open method can make calls of its own that leave
further methods open, so the check follows these too. It is read off the text of the methods.
-/
namespace Hence.Core
namespace Spec

/-- The methods that calls in the body leave open. -/
def Body.during : Body → List String
  | .stop | .ret _ => []
  | .step _ _ (.call _ _ _ _ _ ms) rest => ms ++ rest.during
  | .step _ _ _ rest => rest.during
  | .branch _ _ yes no rest => yes.during ++ (no.during ++ rest.during)
  | .inline _ _ _ _ body rest => body.during ++ rest.during

/-- Every window of the flow opens methods of this list only, whatever the answers are. -/
def Flow.Within (ms : List String) : Flow → Prop
  | .done _ | .fail _ | .stuck => True
  | .call _ none k => ∀ t a, (k t a).Within ms
  | .call _ (some w) k => (∀ n ∈ w.methods, n ∈ ms) ∧ ∀ t a, (k t a).Within ms

variable {p : Core.Spec} {first : Bool} {c : Ctx} {ms : List String}

private theorem step_within {st : Step} (inside : ∀ n ∈ (Body.step 0 [] st .stop).during, n ∈ ms)
    {next : Frame → Flow} (go : ∀ g, (next g).Within ms) (f : Frame) : (st.run p first c f next).Within ms := by
  cases st with
  | call target sig es value trust during =>
    have inside : ∀ n ∈ during, n ∈ ms := fun n m => inside n (List.mem_append_left _ m)
    dsimp only [Step.run]
    repeat' first
      | trivial
      | exact go _
      | (refine ⟨inside,fun t a => ?_⟩; dsimp only)
      | (intro t a; dsimp only)
      | split
  | bind | choose | require | write | emit | send | create =>
    dsimp only [Step.run]
    repeat' first
      | trivial
      | exact go _
      | (intro t a; dsimp only)
      | split

private theorem body_within (b : Body) : ∀ {back : List Nat → Frame → Flow} {next : Frame → Flow},
    (∀ n ∈ b.during, n ∈ ms) → (∀ vs g, (back vs g).Within ms) → (∀ g, (next g).Within ms) →
      ∀ f, (b.run p first c f back next).Within ms := by
  induction b with
  | stop => exact fun _ _ go f => go f
  | ret es =>
    intro back next _ ret _ f
    dsimp only [Body.run]; split
    · exact ret _ f
    · trivial
  | step line names st rest ih =>
    intro back next inside ret go f
    have both : (∀ n ∈ (Body.step 0 [] st .stop).during, n ∈ ms) ∧ ∀ n ∈ rest.during, n ∈ ms := by
      cases st <;> simp only [Body.during,List.append_nil,List.mem_append] at inside ⊢ <;>
        first
        | exact ⟨fun n m => inside n (.inl m),fun n m => inside n (.inr m)⟩
        | exact ⟨fun _ m => absurd m List.not_mem_nil,inside⟩
    exact step_within both.1 (fun g => ih both.2 ret go g) f
  | branch line test yes no rest iy in_ ir =>
    intro back next inside ret go f
    simp only [Body.during,List.mem_append] at inside
    have join (g : Frame) := ir (fun n m => inside n (.inr (.inr m))) ret go {g with env := f.env}
    dsimp only [Body.run]; split
    · trivial
    · exact in_ (fun n m => inside n (.inr (.inl m))) ret join f
    · exact iy (fun n m => inside n (.inl m)) ret join f
  | inline line name names args body rest ib ir =>
    intro back next inside ret go f
    simp only [Body.during,List.mem_append] at inside
    dsimp only [Body.run]; split
    · trivial
    · next vs _ =>
      have after (vs : List Nat) (g : Frame) := ir (fun n m => inside n (.inr m)) ret go {g with env := f.env ++ vs}
      exact ib (fun n m => inside n (.inl m)) after (after []) {f with env := vs}

theorem Method.within {m : Method} (inside : ∀ n ∈ m.body.during, n ∈ ms) (s : State) (args : List Nat) :
    (m.flow p first s c args).Within ms := by
  have last (vs : List Nat) (g : Frame) : (finish p first m.outputs vs g).Within ms := by
    unfold finish; split
    · trivial
    · split <;> trivial
  unfold Method.flow; split
  · trivial
  · split
    · trivial
    · exact body_within m.body inside last (last []) _

end Spec

/-- The methods that can be entered while these are open, by calls at any depth. -/
def Spec.reach (p : Spec) : Nat → List String → List String
  | 0, ms => ms
  | n+1, ms => p.reach n (ms ++
      ((p.methods.filter (ms.contains ·.name)).flatMap (·.body.during)).eraseDups.filter (!ms.contains ·))

/-- No entry while the methods `ms` are open writes the table. The result of `reach` is checked and not trusted.
    If these are all methods, the contract may have no lock, and then ether can arrive as well. -/
def Spec.sealed (p : Spec) (ms : List String) (T : String) : Bool :=
  let r := p.reach p.methods.length ms
  ms.all r.contains && (p.methods.all fun m => !r.contains m.name || (m.body.during.all r.contains && m.body.spares T)) &&
    (!(p.methods.all (r.contains ·.name)) || p.receive.all (·.body.spares T))

/-- What stays the same between two states while the methods `ms` are open. -/
def Spec.Stills (p : Spec) (ms : List String) (s t : Spec.State) : Prop := ∀ T, p.sealed ms T = true → Spec.Same T s t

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
