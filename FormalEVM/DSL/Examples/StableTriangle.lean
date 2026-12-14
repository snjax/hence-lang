import FormalEVM.DSL.Examples.StableCycle

namespace FormalEVM.DSL.Examples.Stable.Triangle

/- A complete A → B → C → A using the whole preceding payout each time.
   The integer root candidates below are checked against both inequalities.
   No executable root finder is needed for verifying a witness. -/

def initial := seeded 301 (10^10)
def first := post .ab initial (10^19) 9999995002496255620
def second := post .bc first 9995995 9995995000999600364
def final := post .ca second 9991996 9992000994502107851

def trace :=
  (plan .ab 300 (10^19) 9999995002496255620).trace ++
  (plan .bc 300 9995995 9995995000999600364).trace ++
  (plan .ca 300 9991996 9992000994502107851).trace

private theorem ab : Priced .ab initial (10^19) 9995995
    30000000000000000000000 9990000004997503744380 := by
  constructor <;> first | decide +kernel | unfold Boundary.Crosses; decide +kernel

private theorem bc : Priced .bc first 9995995 9991996
    30000002001003496858368 9990004004999000399636 := by
  constructor <;> first | decide +kernel | unfold Boundary.Crosses; decide +kernel

private theorem ca : Priced .ca second 9991996 9988004194104307008
    30000004001005496226980 10000007999005497892149 := by
  constructor <;> first | decide +kernel | unfold Boundary.Crosses; decide +kernel

theorem issued : Stable.initializes 301 [] {result := .success 0} empty ∧ History empty initial := by
  have seed := (seed_iff (lp := 301) (lots := 10^10) (by decide) (by decide) (by decide)
    (by decide)).mpr ⟨rfl,rfl⟩
  exact ⟨(deploy_iff (by decide)).mpr ⟨rfl,rfl⟩,
    (History.start empty).call ((Contract.enter_free ..).mpr seed)⟩

private theorem swap {p : Route} {s : State} {amount minimum d v : Nat} {log : List Effect}
    (prior : Journal initial log s) (q : Priced p s amount minimum d v)
    (g : Nat) (eq : p.y s - v = g) :
    Journal initial (log ++ (plan p 300 amount g).trace) (post p s amount g) := by
  subst g
  have valid := (prior.history.progress (issued.2.progress Valid.initial).1).1
  have ok := (q.admits_iff (sender := 300) valid.1 (by decide) (by decide)).mpr ⟨rfl,rfl⟩
  exact prior.call ((Contract.enter_free ..).mpr ok)

theorem cycle : Journal initial trace final := by
  have a := swap (.start _) ab 9999995002496255620 (by decide +kernel)
  have b := swap a bc 9995995000999600364 (by decide +kernel)
  exact swap b ca 9992000994502107851 (by decide +kernel)

theorem loss :
    sent trace 30 = 10^19 ∧ sent trace 40 = received trace 40 ∧ sent trace 50 = received trace 50 ∧
    received trace 30 < sent trace 30 ∧ sent trace 30 - received trace 30 = 11995805895692992 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    cycle.lossA (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by decide +kernel⟩

end FormalEVM.DSL.Examples.Stable.Triangle
