/- A common observation alphabet for the two levels. No EVM or Real imports.
   One label holds the complete input and observation of a step. -/
namespace Blueprint

structure System (S E : Type) where
  initial : S → Prop
  step : S → E → S → Prop

variable {S W E : Type}

inductive Path (m : System S E) : S → List E → S → Prop
  | nil (s) : Path m s [] s
  | cons {s t u e es} : m.step s e t → Path m t es u → Path m s (e :: es) u

def Admits (m : System S E) (es : List E) : Prop :=
  ∃ s t, m.initial s ∧ Path m s es t

def Refines (c : System W E) (m : System S E) : Prop :=
  ∀ es, Admits c es → Admits m es

def Satisfies (m : System S E) (P : List E → Prop) : Prop :=
  ∀ es, Admits m es → P es

-- For example, P may compare two histories with the same suffix of requests.
def Satisfies₂ (m : System S E) (P : List E → List E → Prop) : Prop :=
  ∀ xs ys, Admits m xs → Admits m ys → P xs ys

theorem transfer {c : System W E} {m : System S E} {P}
    (h : Refines c m) (p : Satisfies m P) : Satisfies c P :=
  fun es ok => p es (h es ok)

theorem transfer₂ {c : System W E} {m : System S E} {P}
    (h : Refines c m) (p : Satisfies₂ m P) : Satisfies₂ c P :=
  fun xs ys x y => p xs ys (h xs x) (h ys y)

-- R is only a proof witness. It does not occur in the conclusion of refines.
-- The implementation cannot provide a private filter on visible transitions.
structure Simulation (c : System W E) (m : System S E) (R : W → S → Prop) : Prop where
  start : ∀ w, c.initial w → ∃ s, m.initial s ∧ R w s
  matchStep : ∀ w s e w', R w s → c.step w e w' → ∃ s', m.step s e s' ∧ R w' s'

namespace Simulation
variable {c : System W E} {m : System S E} {R : W → S → Prop}

theorem path (sim : Simulation c m R) {w w' es} (h : Path c w es w') :
    ∀ s, R w s → ∃ s', Path m s es s' ∧ R w' s' := by
  induction h with
  | nil => exact fun s r => ⟨s, .nil _, r⟩
  | cons step _ ih =>
    intro s r
    obtain ⟨t, st, rt⟩ := sim.matchStep _ _ _ _ r step
    obtain ⟨u, tu, ru⟩ := ih t rt
    exact ⟨u, .cons st tu, ru⟩

theorem refines (sim : Simulation c m R) : Refines c m := by
  rintro es ⟨w, _, start, run⟩
  obtain ⟨s, init, r⟩ := sim.start _ start
  obtain ⟨t, steps, _⟩ := sim.path run s r
  exact ⟨s, t, init, steps⟩

end Simulation

-- A total executable system supplies an outcome for any finite request list.
-- The type of the step enforces totality, not success. Success is specified separately.
variable {I O : Type}

def machine (initial : W) (step : W → I → W × O) : System W (I × O) where
  initial := (· = initial)
  step w e t := step w e.1 = (t, e.2)

theorem realizes (initial : W) (step : W → I → W × O) (requests : List I) :
    ∃ es, es.map Prod.fst = requests ∧ Admits (machine initial step) es := by
  suffices ∀ w, ∃ es t, es.map Prod.fst = requests ∧ Path (machine initial step) w es t by
    obtain ⟨es,t,visible,run⟩ := this initial
    exact ⟨es,visible,initial,t,rfl,run⟩
  induction requests with
  | nil => exact fun w => ⟨[],w,rfl,.nil w⟩
  | cons i rest ih =>
    intro w
    obtain ⟨es,t,visible,run⟩ := ih (step w i).1
    exact ⟨(i,(step w i).2) :: es,t,congrArg (List.cons i) visible, .cons rfl run⟩

end Blueprint
