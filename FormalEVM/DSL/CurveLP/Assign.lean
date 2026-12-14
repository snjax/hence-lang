import FormalEVM.DSL.CurveLP.State

namespace FormalEVM.DSL

abbrev Assignments := List (Key × Nat)

def Assignments.apply : State → Assignments → State
  | s, [] => s
  | s, (k,v) :: xs => apply (replace s k v) xs

def Assignments.writes (xs : Assignments) := xs.map fun x => Update.assign x.1 x.2

theorem Assignments.equivalent (xs : Assignments) (d : (xs.map Prod.fst).Nodup)
    {s t : State} : Equations (writes xs) s t ↔ t = apply s xs := by
  induction xs generalizing s with
  | nil =>
    simp only [apply,writes,List.map_nil]
    exact ⟨fun h => funext fun k => h.frame (by simp),by rintro rfl k; simp [equation,Equation.holds]⟩
  | cons head xs ih =>
    obtain ⟨k,n⟩ := head
    simp only [List.map_cons,List.nodup_cons] at d
    have absent : equation k (writes xs) = {} := by
      apply equation_untouched
      intro u h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact fun eq => d.1 (List.mem_map.mpr ⟨x,hx,eq⟩)
    rw [apply,←ih d.2]
    change Equations (.assign k n :: writes xs) s t ↔ _
    apply forall_congr'
    intro key
    by_cases eq : k = key
    · subst key; simp [equation,Update.target,Equation.holds,replace,absent]
    · simp [equation,Update.target,replace,eq]

theorem Assignments.funded (xs : Assignments) (s : State) :
    underfunded s (writes xs) = false := by
  have noDebit (k : Key) : (equation k (writes xs)).minus = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (equation k (.assign a.1 a.2 :: writes xs)).minus = 0
      simp only [equation]; split <;> exact ih
  simp only [underfunded,List.any_eq_false]
  intro u _
  unfold Equation.underfunded
  rw [noDebit]
  split <;> simp

end FormalEVM.DSL
