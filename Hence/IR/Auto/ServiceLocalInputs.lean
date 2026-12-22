import Hence.IR.Auto.JournalBudget
import Hence.IR.Auto.ServiceAdmits
import Hence.IR.Auto.ServiceTopology
import Hence.World.CodeObservations

/-! Preflight for direct requests to heterogeneous deployments. An image may
    be entirely local, or its model may certify just the selected inputs.
    The latter rule may use the audited state at the end of each prefix. -/
namespace Hence.IR.Auto.ServiceReplay.ServiceRoots.LocalInputs
open World World.Execution Proof
attribute [local irreducible] run

private def localCalls (roots plan : List Bundle.Item) (test : Frame → Bool) (xs : List Request) : Bool :=
  let sites := Bundle.sites roots ++ Bundle.sites (plan.filter fun d => Coverage.localOnly d.image)
  xs.all fun i => i.frame.codeAt == i.frame.owner && sites.contains i.frame.owner && test i.frame

/-- Free calls need no starting state. -/
def preflight (roots plan : List Bundle.Item) (test : Frame → Bool) (xs : List Request) : Bool :=
  xs.all (fun i => i.frame.value == 0 && i.fee.isNone) && localCalls roots plan test xs

/-- Reserve full fees and value per payer using only the starting balances and code. -/
def budgeted (roots plan : List Bundle.Item) (test : Frame → Bool) (j : State)
    (xs : List Request) : Bool :=
  Budget.check j xs && localCalls roots plan test xs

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

theorem of_free (pass : preflight roots plan test xs = true) :
    budgeted roots plan test j xs = true := by
  obtain ⟨free,calls⟩ := Bool.and_eq_true_iff.mp pass
  exact Bool.and_eq_true_iff.mpr ⟨Budget.free free,calls⟩

def Rule (roots plan : List Bundle.Item) (test : Frame → Bool) (j : State)
    (admitted : List Request → Prop := Admits plan (fun _ _ => True) Coverage.Ordinary j) : Prop :=
  ∀ {past qs k}, driveJournal j past = some (qs,k) →
      admitted past → Silent test qs →
      ∀ d ∈ roots, ∀ i : Request, i.frame.owner = d.target → i.frame.codeAt = i.frame.owner →
        test i.frame = true → ∃ o, run (i.credit k) i.frame = some o ∧ o.observed = []

/-- A local input needs only the installed code and exclusion of native
    precompiles. Code elsewhere in the world can contain CREATE. Each
    executed prefix supplies its own journal and direct target check. -/
theorem executeBudgetedAt (installed : Bundle.Installed plan j)
    (native : ∀ d ∈ plan, Calls.precompile d.target = false) (subset : roots ⊆ plan)
    (model : Rule roots plan test j (fun past => past.all (inPlan plan) = true))
    (pass : budgeted roots plan test j xs = true) :
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      xs.all (inPlan plan) = true ∧ Silent test qs := by
  obtain ⟨funded,pass⟩ := Bool.and_eq_true_iff.mp pass
  simp only [localCalls,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem,List.mem_append] at pass
  rw [← List.reverse_reverse xs] at funded pass ⊢
  generalize xs.reverse = ys at funded pass ⊢
  induction ys with
  | nil => exact ⟨[],j,rfl,rfl,by simp [Silent]⟩
  | cons i ys ih =>
    rw [List.reverse_cons] at funded pass ⊢
    obtain ⟨qs,k,played,fit,silent⟩ := ih (Budget.initial funded)
      (fun x h => pass _ (List.mem_append_left _ h))
    have paid := Budget.payable funded (fun x h => (pass x (List.mem_append_left _ h)).1.1) played
    obtain ⟨⟨direct,site⟩,check⟩ := pass i (List.mem_append_right _ (.head _))
    have next : ∃ o, run (i.credit k) i.frame = some o ∧ o.observed = [] := by
      rcases site with root | leaf
      · obtain ⟨d,mem,own⟩ := List.mem_map.mp root
        exact model played fit silent d mem i own.symm direct check
      obtain ⟨d,mem,own⟩ := List.mem_map.mp leaf
      obtain ⟨m,ok⟩ := List.mem_filter.mp mem
      have addr := direct.trans own.symm
      have img := (ServiceNetwork.observe installed played).1.of_code (i.images k) d m
      rw [← addr] at img
      obtain ⟨o,ran⟩ := Coverage.local_total ok img (by rw [addr]; exact native d m)
      exact ⟨o,ran,Coverage.local_quiet ok img ran⟩
    obtain ⟨o,ran,empty⟩ := next
    have done := snoc played paid ran
    refine ⟨_,_,done,?_,?_⟩
    · simp only [inPlan,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]
      intro x mem
      refine ⟨(pass x mem).1.1,?_⟩
      rcases (pass x mem).1.2 with root | leaf
      · exact List.map_subset _ subset root
      obtain ⟨d,used,own⟩ := List.mem_map.mp leaf
      exact List.mem_map.mpr ⟨d,(List.mem_filter.mp used).1,own⟩
    · intro q mem
      rcases List.mem_append.mp mem with h | h
      · exact silent _ h
      cases List.mem_singleton.mp h
      exact ⟨empty,check⟩

theorem executeBudgeted (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) (subset : roots ⊆ plan)
    (model : Rule roots plan test j)
    (pass : budgeted roots plan test j xs = true) :
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      Admits plan (fun _ _ => True) Coverage.Ordinary j xs ∧ Silent test qs := by
  have step : Rule roots plan test j (fun past => past.all (inPlan plan) = true) :=
    fun ran sites => model ran (Admits.of_inPlan ran sites)
  obtain ⟨qs,k,ran,sites,silent⟩ :=
    executeBudgetedAt installed (fun d m => (linked d m).native) subset step pass
  exact ⟨qs,k,ran,Admits.of_inPlan ran sites,silent⟩

theorem execute (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) (subset : roots ⊆ plan)
    (model : Rule roots plan test j)
    (pass : preflight roots plan test xs = true) :
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      Admits plan (fun _ _ => True) Coverage.Ordinary j xs ∧ Silent test qs :=
  executeBudgeted installed linked subset model (of_free pass)

end Hence.IR.Auto.ServiceReplay.ServiceRoots.LocalInputs
