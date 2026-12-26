import Hence.Core.Theory.Stuck

/-!
A constructor that asks nobody. In a history the creation has no calls to others (`Born`), and the compiler has none in creation code.
So a source whose constructor calls, pays or creates another contract would have creations that no history shows. `hence_import` refuses
it, and `Sure` says that there is none.
-/
namespace Hence.Core.Spec

/-- What the compiler says about a step that it does not support in a constructor, see `call` and `create` in backend/core/cfg.py. -/
def Step.refused : Step → Option String
  | .call .. => some "a constructor does not support a call of another contract yet. Write it into a method that works only once"
  | .send .. => some "a constructor does not support a payment of ether yet. Write it into a method that works only once"
  | .create name .. => some s!"a constructor does not support the creation of another contract yet. Create {name} in a method"
  | _ => none

/-- Every such step with its line, also in branches and in the transitions that the body uses. -/
def Body.refused : Body → List (Nat × String)
  | .stop | .ret _ => []
  | .step line _ s rest => (s.refused.map (line,·)).toList ++ rest.refused
  | .branch _ _ yes no rest => yes.refused ++ no.refused ++ rest.refused
  | .inline _ _ _ _ body rest => body.refused ++ rest.refused

/-- Ends without a request. -/
def Flow.Silent : Flow → Prop
  | .call .. => False
  | _ => True

theorem Flow.Silent.goes : ∀ {f : Flow} {xs : List Act} {o : Outcome}, f.Silent → f.Goes xs o → xs = []
  | _, [], _, _, _ => rfl
  | .call .., _ :: _, _, q, _ => q.elim
  | .done _, _ :: _, _, _, g | .fail _, _ :: _, _, _, g | .stuck, _ :: _, _, _, g => g.elim

variable {p : Core.Spec} {first : Bool} {c : Ctx}

private theorem step_silent {st : Step} (none : st.refused = none) {next : Frame → Flow} (go : ∀ g, (next g).Silent) (f : Frame) :
    (st.run p first c f next).Silent := by
  cases st with
  | call | send | create => simp [Step.refused] at none
  | _ => dsimp only [Step.run]; repeat' split
         all_goals first | exact go _ | trivial

private theorem body_silent (b : Body) (none : b.refused = []) : ∀ {back : List Nat → Frame → Flow} {next : Frame → Flow},
    (∀ vs g, (back vs g).Silent) → (∀ g, (next g).Silent) → ∀ f, (b.run p first c f back next).Silent := by
  induction b with
  | stop => exact fun _ go => go
  | ret es => intro back next ret _ f; dsimp only [Body.run]; split
              · exact ret _ _
              · trivial
  | step line names st rest ih =>
    simp only [Body.refused,List.append_eq_nil_iff,Option.toList_eq_nil_iff,Option.map_eq_none_iff] at none
    exact fun ret go => step_silent none.1 (ih none.2 ret go)
  | branch line test yes no rest iy in_ ir =>
    simp only [Body.refused,List.append_eq_nil_iff] at none
    intro back next ret go f
    dsimp only [Body.run]; split
    · trivial
    · exact in_ none.1.2 ret (fun g => ir none.2 ret go _) f
    · exact iy none.1.1 ret (fun g => ir none.2 ret go _) f
  | inline line name names args body rest ib ir =>
    simp only [Body.refused,List.append_eq_nil_iff] at none
    intro back next ret go f
    dsimp only [Body.run]; split
    · trivial
    · exact ib none.1 (fun vs g => ir none.2 ret go _) (fun g => ir none.2 ret go _) _

/-- **Such a creation asks nobody**, so the histories have every creation that succeeds. -/
theorem create_silent (none : p.creation.body.refused = []) {args : List Nat} {xs : List Act} {r : Outcome} (h : (p.create c args).Goes xs r) : xs = [] := by
  refine Flow.Silent.goes ?_ h
  unfold Spec.create Method.flow
  have ends (vs : List Nat) (g : Frame) : (finish p true p.creation.outputs vs g).Silent := by
    unfold finish
    repeat' split
    all_goals trivial
  repeat' split
  all_goals first | trivial | exact body_silent _ none ends (ends []) _

theorem silent_all (none : p.creation.body.refused.isEmpty = true) : ∀ c args xs r, (p.create c args).Goes xs r → xs = [] :=
  fun _ _ _ _ => create_silent (List.isEmpty_iff.mp none)

end Hence.Core.Spec
