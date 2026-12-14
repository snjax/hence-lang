import Quota

/- Properties of the approved model. This file imports no implementation. -/
namespace Quota

theorem migration (m : Map) (h : Valid (.v1 m)) :
    Carry m (extend m) ∧ Valid (.v2 (extend m)) ∧
      ∀ b, Carry m b → b = extend m := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨h, fun _ => Nat.zero_le _⟩, ?_⟩
  rintro ⟨l,u⟩ ⟨same, empty⟩
  have hl : l = m := funext same
  have hu : u = zero := funext empty
  rw [hl,hu]
  rfl

theorem reset_not_enough (a : Account) :
    Valid (.v1 (assign zero a 1)) ∧ Valid (.v2 (extend zero)) ∧
      ¬ Carry (assign zero a 1) (extend zero) := by
  refine ⟨?_, ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, ?_⟩
  · intro b
    unfold assign
    split
    · decide
    · exact Nat.zero_le _
  · intro h
    have eq := h.1 a
    simp [extend, assign, zero] at eq

-- Any prefix is allowed. The claim concerns adjacent observations even if
-- the upgrade request was rejected or the protocol was already upgraded.
def StableReads (es : List Event) : Prop :=
  ∀ pre post a x y sender caller other reply,
    es = pre ++ [((⟨sender, .available a⟩ : Request), .amount x),
                 (⟨caller, .upgrade⟩, reply),
                 (⟨other, .available a⟩, .amount y)] ++ post →
    x = y

private theorem stablePath (admin : Account) {s t : State} {es : List Event}
    (run : Blueprint.Path (spec admin) s es t) : StableReads es := by
  intro pre post a x y sender caller other reply eq
  rw [List.append_assoc] at eq
  subst es
  induction pre generalizing s with
  | cons e rest ih =>
    cases run with
    | cons _ tail => exact ih tail
  | nil =>
    cases run with
    | cons first tail =>
      cases tail with
      | cons second tail =>
        cases tail with
        | cons third _ =>
          simp only [spec, Blueprint.machine] at first second third
          cases s <;> simp [step] at first <;> obtain ⟨rfl,rfl⟩ := first
          · by_cases h : caller = admin <;> simp [step,h] at second <;>
              obtain ⟨rfl,rfl⟩ := second <;> simp [step,extend,zero] at third <;> exact third.2
          · simp [step] at second
            obtain ⟨rfl,rfl⟩ := second
            simp [step] at third
            exact third.2

theorem stableReads (admin : Account) :
    Blueprint.Satisfies (spec admin) StableReads := by
  rintro _ ⟨_,_,_,run⟩
  exact stablePath admin run

end Quota
