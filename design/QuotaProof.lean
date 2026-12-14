import QuotaLayout

namespace Quota

theorem preserves (admin : Account) (s : State) (i : Request) (h : Valid s) :
    Valid (step admin s i).1 := by
  rcases i with ⟨sender, op⟩
  cases s with
  | v1 m =>
    cases op with
    | setLimit a n =>
      simp only [step]
      split
      · next good =>
        intro b
        unfold assign
        split
        · exact good.2
        · exact h b
      · exact h
    | upgrade =>
      simp only [step]
      split
      · exact ⟨h, fun _ => Nat.zero_le _⟩
      · exact h
    | _ => exact h
  | v2 b =>
    cases op with
    | consume n =>
      simp only [step]
      split
      · next good =>
        refine ⟨h.1, ?_⟩
        intro a
        simp only [assign]
        split
        · next same => subst a; exact good
        · exact h.2 a
      · exact h
    | _ => exact h

end Quota

namespace Quota.Layout

-- Slot operations with total mathematical arithmetic between reads and writes.
-- The version switch is a single write, independent of the number of accounts.
def run (admin : Account) (w : Store) (i : Request) : Store × Reply :=
  let oldVersion := (w version).val = 1
  match i.op with
  | .setLimit a n =>
    if oldVersion ∧ i.sender = admin ∧ n ≤ cap then
      (write w (limitSlot a) n, .ok) else (w, .denied)
  | .upgrade =>
    if oldVersion ∧ i.sender = admin then (write w version 2, .ok) else (w, .denied)
  | .consume n =>
    let total := (w (usedSlot i.sender)).val + n
    if (w version).val = 2 ∧ total ≤ (w (limitSlot i.sender)).val then
      (write w (usedSlot i.sender) total, .ok) else (w, .denied)
  | .available a =>
    (w, .amount ((w (limitSlot a)).val - (w (usedSlot a)).val))

def impl (admin : Account) := Blueprint.machine init (run admin)

theorem upgradeAuthorized (admin sender : Account) (w : Store) :
    (run admin w ⟨sender, .upgrade⟩).2 = .ok ↔
      (w version).val = 1 ∧ sender = admin := by
  simp only [run]
  split <;> simp_all

theorem localStep (admin : Account) {w : Store} {s : State} (r : Rep w s)
    (good : Valid s) (i : Request) :
    (run admin w i).2 = (step admin s i).2 ∧
    Rep (run admin w i).1 (step admin s i).1 := by
  rcases i with ⟨sender,op⟩
  cases s with
  | v1 m =>
    have tag : (w version).val = 1 := r.1
    have limits : Limits w m := r.2.1
    have fresh : Used w zero := r.2.2
    cases op with
    | setLimit a n =>
      by_cases h : sender = admin ∧ n ≤ cap
      · simp only [run, step, tag, true_and, h, ↓reduceIte]
        exact setLimit r a h.2
      · simp only [run, step, tag, true_and, h, ↓reduceIte]
        exact r
    | upgrade =>
      by_cases h : sender = admin
      · simp only [run, step, tag, true_and, h, ↓reduceIte]
        exact (switchVersion r).1
      · simp only [run, step, tag, true_and, h, ↓reduceIte]
        exact r
    | consume n =>
      simp [run, step, tag, r]
    | available a =>
      simp [run, step, limits a, fresh a, zero, r]
  | v2 b =>
    have tag : (w version).val = 2 := r.1
    have limits : Limits w b.limit := r.2.1
    have used : Used w b.used := r.2.2
    cases op with
    | consume n =>
      simp only [run, step, tag, true_and, used sender, limits sender]
      split
      · next h => exact ⟨rfl, consume r sender (Nat.le_trans h (good.1 sender))⟩
      · exact ⟨rfl, r⟩
    | available a => simp [run, step, limits a, used a, r]
    | _ => simp [run, step, tag, r]

theorem simulates (admin : Account) :
    Blueprint.Simulation (impl admin) (spec admin) (fun w s => Rep w s ∧ Valid s) := by
  constructor
  · intro w initEq
    change w = init at initEq
    subst w
    exact ⟨.v1 zero, rfl, initial, fun _ => Nat.zero_le _⟩
  · rintro w s ⟨i,o⟩ t ⟨r,good⟩ phys
    change run admin w i = (t,o) at phys
    obtain ⟨out, state⟩ := localStep admin r good i
    rw [phys] at out state
    refine ⟨(step admin s i).1, ?_, state, preserves admin s i good⟩
    change step admin s i = (_,o)
    rw [show o = (step admin s i).2 from out]

theorem allHistories (admin : Account) : Blueprint.Refines (impl admin) (spec admin) :=
  (simulates admin).refines

theorem everyRequestList (admin : Account) (is : List Request) :
    ∃ es, es.map Prod.fst = is ∧ Blueprint.Admits (impl admin) es :=
  Blueprint.realizes init (run admin) is

end Quota.Layout
