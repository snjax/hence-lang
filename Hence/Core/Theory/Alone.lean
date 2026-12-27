import Hence.Core.Theory.Run

/-!
Contracts that let nobody in while they wait. No method of such a contract has `during`, so its calls come one after
another, and `Call.inside` is empty.
-/
namespace Hence.Core.Spec

def Step.shut : Step → Bool
  | .call _ _ _ _ _ during _ => during.isEmpty
  | _ => true
def Body.shut : Body → Bool
  | .stop | .ret _ => true
  | .step _ _ s rest => s.shut && rest.shut
  | .branch _ _ yes no rest => yes.shut && no.shut && rest.shut
  | .inline _ _ _ _ body rest => body.shut && rest.shut
def shut (p : Core.Spec) : Bool := (p.creation :: p.methods ++ p.receive.toList).all (·.body.shut)

/-- No method lets others in while it waits (`during`). `hence_import` gives this for each contract where it is true. -/
class OneCallAtATime (p : Core.Spec) : Prop where
  shut : Spec.shut p = true

/-- No request of the flow opens a window. -/
def Flow.Shut : Flow → Prop
  | .done _ | .fail _ | .stuck => True
  | .call _ w k => w = none ∧ ∀ s a, (k s a).Shut

variable {p : Core.Spec} {c : Ctx} {first : Bool}

private theorem finish_shut {outs : List Slot} {vs : List Nat} {f : Frame} : (finish p first outs vs f).Shut := by
  unfold finish
  split
  · trivial
  · split <;> trivial

private theorem step_shut {f : Frame} {next : Frame → Flow} (st : Step) (closed : st.shut = true) (ok : ∀ g, (next g).Shut) :
    (st.run p first c f next).Shut := by
  cases st with
  | call _ _ _ _ _ during _ =>
    have none_ : during = [] := List.isEmpty_iff.mp closed
    subst none_
    unfold Step.run
    dsimp only
    repeat' first
      | trivial
      | exact ok _
      | (refine ⟨rfl,fun s a => ?_⟩; dsimp only)
      | split
  | _ =>
    unfold Step.run
    dsimp only
    repeat' first
      | trivial
      | exact ok _
      | (refine ⟨rfl,fun s a => ?_⟩; dsimp only)
      | split

private theorem body_shut (body : Body) : body.shut = true → ∀ {f : Frame} {back : List Nat → Frame → Flow} {next : Frame → Flow},
    (∀ vs g, (back vs g).Shut) → (∀ g, (next g).Shut) → (body.run p first c f back next).Shut := by
  induction body with
  | stop => intro _ f back next _ hn; exact hn _
  | ret es => intro _ f back next hb _; rw [Body.run]; split; exact hb _ _; trivial
  | step _ _ st rest ih =>
    intro closed f back next hb hn
    have ⟨one,more⟩ := (Bool.and_eq_true _ _).mp closed
    rw [Body.run]; exact step_shut st one fun g => ih more hb hn
  | branch _ test yes no rest iy ino ir =>
    intro closed f back next hb hn
    have ⟨two,more⟩ := (Bool.and_eq_true _ _).mp closed
    have ⟨y,n⟩ := (Bool.and_eq_true _ _).mp two
    rw [Body.run]
    split
    · trivial
    · exact ino n hb fun g => ir more hb hn
    · exact iy y hb fun g => ir more hb hn
  | inline _ _ _ args body rest ib ir =>
    intro closed f back next hb hn
    have ⟨one,more⟩ := (Bool.and_eq_true _ _).mp closed
    rw [Body.run]
    split
    · trivial
    · exact ib one (fun vs g => ir more hb hn) fun g => ir more hb hn

theorem enter_shut [closed : OneCallAtATime p] (s : State) (i : Input) : (p.enter s c i).Shut := by
  have all := List.all_eq_true.mp closed.shut
  have flow (m : Method) (mem : m ∈ p.creation :: p.methods ++ p.receive.toList) (args : List Nat) : (m.flow p false s c args).Shut := by
    unfold Method.flow
    split
    · trivial
    split
    · trivial
    exact body_shut m.body (all m mem) (fun _ _ => finish_shut) fun _ => finish_shut
  unfold Spec.enter
  split
  · trivial
  · split
    next m e => exact flow m (by simp [e]) _
    · trivial
  · split
    next m e => exact flow m (by simp [List.mem_of_find?_eq_some e]) _
    · trivial

theorem Succeeds.nobody {me now : Nat} {f : Flow} {acts : List Act} {xs : List Entered} {r : Outcome} (h : Succeeds p me now f acts xs r) :
    f.Shut → xs = [] := by
  induction h using Succeeds.rec (motive_1 := fun _ _ _ _ _ _ => True) with
  | none | call => trivial
  | done r => exact fun _ => rfl
  | shut s a _ ih => exact fun closed => ih (closed.2 _ _)
  | window => exact fun closed => nomatch closed.1

/-- Nobody else calls such a contract while one of its calls is waiting. -/
theorem Call.Fits.inside_nil [OneCallAtATime p] {me : Nat} {s : State} {c : Call} (h : c.Fits p me s) : c.inside = [] :=
  h.goes.nobody (enter_shut _ _)

theorem Run.inside_nil [OneCallAtATime p] {me : Nat} {s t : State} {cs : List Call} (h : Run p me s cs t) : ∀ c ∈ cs, c.inside = [] := by
  induction h with
  | nil => simp
  | cons fits _ ih => simpa using ⟨fits.inside_nil,ih⟩

end Hence.Core.Spec
