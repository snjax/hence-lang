import Hence.IR.Auto.ServiceAdmits
import Hence.IR.Auto.ServiceTopology
import Hence.World.CodeObservations

/-! Preflight for free requests to heterogeneous deployments. An image may
    be entirely local, or its model may certify just the selected inputs.
    The latter rule may use the audited state at the end of each prefix. -/
namespace Hence.IR.Auto.ServiceReplay.ServiceRoots.LocalInputs
open World World.Execution Proof
attribute [local irreducible] run

def preflight (roots plan : List Bundle.Item) (test : Frame → Bool) (xs : List Request) : Bool :=
  let sites := Bundle.sites roots ++ Bundle.sites (plan.filter fun d => Coverage.localOnly d.image)
  xs.all fun i => i.frame.value == 0 && i.fee.isNone && i.frame.codeAt == i.frame.owner &&
    sites.contains i.frame.owner && test i.frame

def Silent (test : Frame → Bool) (qs : List RecordedCall) :=
  ∀ q ∈ qs, q.receipt.observed = [] ∧ test q.frame = true

variable {roots plan : List Bundle.Item} {j k : State} {test : Frame → Bool}
  {xs : List Request} {qs : List RecordedCall}

private theorem snoc (ran : driveJournal j xs = some (qs,k)) {i : Request} {o : Outcome}
    (paid : i.payable k) (last : run (i.credit k) i.frame = some o) :
    driveJournal j (xs ++ [i]) = some (qs ++ [i.record k o],i.settle k o) := by
  induction xs generalizing j qs with
  | nil =>
    cases Option.some.inj ran
    simp only [List.nil_append,driveJournal,paid,not_true_eq_false,ite_false,last,
      bind,Option.bind,pure,Pure.pure]
  | cons x xs ih =>
    rw [driveJournal] at ran
    split at ran
    · contradiction
    next ok =>
      obtain ⟨a,step,tail⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨rs,z⟩,past,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj eq
      simp only [List.cons_append,driveJournal,ite_eq_right ok,step,
        bind,Option.bind,ih past,pure,Pure.pure]

/-- No execution, journal, ambient policy or dynamic coverage check is an
    input to preflight. The prefix appears only in the proof of the model rule. -/
theorem execute (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) (subset : roots ⊆ plan)
    (model : ∀ {past qs k}, driveJournal j past = some (qs,k) →
      Admits plan (fun _ _ => True) Coverage.Ordinary j past → Silent test qs →
      ∀ d ∈ roots, ∀ i : Request, i.frame.owner = d.target → i.frame.codeAt = i.frame.owner →
        test i.frame = true → ∃ o, run (i.credit k) i.frame = some o ∧ o.observed = [])
    (pass : preflight roots plan test xs = true) :
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      Admits plan (fun _ _ => True) Coverage.Ordinary j xs ∧ Silent test qs := by
  simp only [preflight,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,
    List.contains_iff_mem,List.mem_append] at pass
  rw [← List.reverse_reverse xs] at pass ⊢
  generalize xs.reverse = ys at pass ⊢
  induction ys with
  | nil => exact ⟨[],j,rfl,trivial,by simp [Silent]⟩
  | cons i ys ih =>
    rw [List.reverse_cons] at pass ⊢
    obtain ⟨qs,k,played,fit,silent⟩ := ih (fun x h => pass _ (List.mem_append_left _ h))
    obtain ⟨⟨⟨⟨zero,fee⟩,direct⟩,site⟩,check⟩ := pass i (List.mem_append_right _ (.head _))
    have next : ∃ o, run (i.credit k) i.frame = some o ∧ o.observed = [] := by
      rcases site with root | leaf
      · obtain ⟨d,mem,own⟩ := List.mem_map.mp root
        exact model played fit silent d mem i own.symm direct check
      obtain ⟨d,mem,own⟩ := List.mem_map.mp leaf
      obtain ⟨m,ok⟩ := List.mem_filter.mp mem
      have addr := direct.trans own.symm
      have img := (ServiceNetwork.observe installed played).1.of_code (i.images k) d m
      rw [← addr] at img
      obtain ⟨o,ran⟩ := Coverage.local_total ok img (by rw [addr]; exact (linked d m).native)
      exact ⟨o,ran,Coverage.local_quiet ok img ran⟩
    obtain ⟨o,ran,empty⟩ := next
    have done := snoc played (Request.free.payable ⟨zero,fee⟩ k) ran
    refine ⟨_,_,done,Admits.of_run done ?_,?_⟩
    · intro x mem
      refine ⟨(pass x mem).1.1.2,?_⟩
      rcases (pass x mem).1.2 with root | leaf
      · exact List.map_subset _ subset root
      obtain ⟨d,used,own⟩ := List.mem_map.mp leaf
      exact List.mem_map.mpr ⟨d,(List.mem_filter.mp used).1,own⟩
    · intro q mem
      rcases List.mem_append.mp mem with h | h
      · exact silent _ h
      cases List.mem_singleton.mp h
      exact ⟨empty,check⟩

end Hence.IR.Auto.ServiceReplay.ServiceRoots.LocalInputs
