import Hence.IR.Auto.ServiceVisits

/-! Recover root admission from an already executed service journal.
    Requests may pay fees and can include discarded or reverted calls. -/
namespace Hence.IR.Auto.ServiceReplay.ServiceRoots
open World World.Execution Proof
attribute [local irreducible] run

variable {j k : State} {xs : List Request} {qs : List RecordedCall}

theorem journalOrder (played : driveJournal j xs = some (qs,k)) :
    qs.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) := by
  induction xs generalizing j qs with
  | nil =>
    simp only [driveJournal, Option.some.injEq, Prod.mk.injEq] at played
    exact played.1 ▸ rfl
  | cons i rest ih =>
    simp only [driveJournal, bind, Option.bind, pure, Pure.pure] at played
    split at played
    · contradiction
    split at played
    · contradiction
    dsimp only at played
    split at played
    · contradiction
    next result tail =>
      obtain ⟨_,_⟩ := result
      cases played
      exact congrArg (List.cons (i.frame,i.keep)) (ih tail)

/-- No ABI restriction. Execution itself witnesses payment and ordinary
    reachability, but the direct calls must target sites in the bundle. -/
theorem Admits.of_run {net : List Bundle.Item} (played : driveJournal j xs = some (qs,k))
    (sites : ∀ i ∈ xs, i.frame.codeAt = i.frame.owner ∧ i.frame.owner ∈ Bundle.sites net) :
    Admits net (fun _ _ => True) Coverage.Ordinary j xs := by
  refine checkRoots.sound (admit := fun _ _ => true) (fun _ => trivial) played ?_
  simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem,
    beq_iff_eq, and_true]
  intro q m
  have pair : (q.frame,q.keep) ∈ xs.map (fun i => (i.frame,i.keep)) := by
    rw [← journalOrder played]
    exact List.mem_map.mpr ⟨q,m,rfl⟩
  obtain ⟨i,mem,eq⟩ := List.mem_map.mp pair
  have same : i.frame = q.frame := congrArg Prod.fst eq
  rw [← same]
  exact (sites i mem).symm

def inPlan (ds : List Bundle.Item) (i : Request) : Bool :=
  i.frame.codeAt == i.frame.owner && (Bundle.sites ds).contains i.frame.owner

theorem Admits.of_inPlan {plan : List Bundle.Item} (played : driveJournal j xs = some (qs,k))
    (sites : xs.all (inPlan plan) = true) :
    Admits plan (fun _ _ => True) Coverage.Ordinary j xs := by
  apply Admits.of_run played
  simpa only [inPlan,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem] using sites

end Hence.IR.Auto.ServiceReplay.ServiceRoots
