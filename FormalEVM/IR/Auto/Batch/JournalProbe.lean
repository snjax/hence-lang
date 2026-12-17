import FormalEVM.IR.Auto.Batch.JournalDirect
import FormalEVM.IR.Auto.Batch.QueryNetwork
import FormalEVM.IR.Auto.TextProvider

/-! An admission alternative for dynamic peers. Instead of requiring a selector
    list, evaluate the request envelopes on the activated ledger. A revert,
    exceptional exit or discarded transaction is a modeled result. If replay
    stops, diagnose the first obstruction after a certified journal prefix. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay Proof ProjectReplay
attribute [local irreducible] World.Execution.run Creation.run Token.Cell.key Token.Cell.slot

/-- Structural dispatch only. Solvency is checked against the preceding settlement. -/
def direct (a : Deployment) (xs : List Request) : Bool :=
  let sites := Bundle.sites a.network
  xs.all fun i => i.frame.codeAt == i.frame.owner && sites.contains i.frame.owner

theorem direct.iff {a : Deployment} {xs : List Request} :
    direct a xs = true ↔ ∀ i ∈ xs, i.frame.codeAt = i.frame.owner ∧
      i.frame.owner ∈ Bundle.sites a.network := by
  simp only [direct,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]

/-- No calldata filtering and no supplied observations. -/
def complete (a : Deployment) (xs : List Request) : Bool :=
  direct a xs && (driveJournal a.entry xs).isSome

/-- The length of the recorded prefix is the first unsupported index when
    shorter than the input. The ledger includes settlement of the prefix. -/
def inspect (j : State) : List Request → List RecordedCall × State
  | [] => ([],j)
  | i :: rest =>
    if ¬ i.payable j then ([],j) else
      match World.Execution.run (i.credit j) i.frame with
      | none => ([],j)
      | some o =>
        let result := inspect (i.settle j o) rest
        (i.record j o :: result.1,result.2)

theorem inspect.sound {j k : State} {xs : List Request} {qs : List RecordedCall}
    (result : inspect j xs = (qs,k)) :
    ∃ past later, xs = past ++ later ∧ driveJournal j past = some (qs,k) ∧
      ∀ i tail, later = i :: tail → i.payable k → World.Execution.run (i.credit k) i.frame = none := by
  induction xs generalizing j qs with
  | nil =>
    cases result
    exact ⟨[],[],rfl,rfl,by simp⟩
  | cons i xs ih =>
    by_cases unpaid : ¬ i.payable j
    · rw [inspect,ite_eq_left unpaid] at result
      cases result
      exact ⟨[],i::xs,rfl,rfl,by rintro _ _ eq; cases eq; exact fun h => absurd h unpaid⟩
    have pay := Decidable.of_not_not unpaid
    rw [inspect,ite_eq_right (fun h => h pay)] at result
    cases h : World.Execution.run (i.credit j) i.frame with
    | none =>
      rw [h] at result
      cases result
      exact ⟨[],i::xs,rfl,rfl,by rintro _ _ eq; cases eq; exact fun _ => h⟩
    | some o =>
      generalize t : inspect (i.settle j o) xs = pair
      obtain ⟨rs,l⟩ := pair
      simp only [h,t] at result
      cases result
      obtain ⟨p,r,eq,ran,stop⟩ := ih t
      exact ⟨i::p,r,by rw [eq]; rfl,by simp [driveJournal,pay,h,ran],stop⟩

theorem automaticComplete {d : Option Deployment} {roots : List Root}
    {providers : List Address} {books : List Book} (installed : d.isSome = true) :
    Automatic d roots providers books complete := by
  obtain ⟨a,deployed⟩ := Option.isSome_iff_exists.mp installed
  refine ⟨a,deployed,?_⟩
  intro xs ok
  obtain ⟨inputs,ran⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨qs,k⟩,played⟩ := Option.isSome_iff_exists.mp ran
  have sites := direct.iff.mp inputs
  exact automaticOfRun deployed played sites

/-- The unhandled root index and a storage diagnostic, obtained from the
    prefix before the failing attempt. Interpret this on direct requests only.
    No assumption that an arbitrary failing input used the selected slot. -/
def obstruction (a : Deployment) (xs : List Request) (token : Address) (key : Nat) :
    Option (Nat × Address × Nat × Nat) := do
  let (qs,k) := inspect a.entry xs
  let i ← xs[qs.length]?
  return (qs.length,i.frame.owner,Region.sig (World.Pure.input i.frame),
    (project (i.credit k) token).current key)

private theorem inspect.full (j : State) (xs : List Request) :
    xs[(inspect j xs).1.length]? = none ↔ (driveJournal j xs).isSome = true := by
  induction xs generalizing j with
  | nil => simp [driveJournal]
  | cons i xs ih =>
    rw [inspect,driveJournal]
    split
    · simp
    cases h : World.Execution.run (i.credit j) i.frame with
    | none => simp
    | some o =>
      have tail := ih (i.settle j o)
      cases h : driveJournal (i.settle j o) xs <;>
        simp only [h,bind,Option.bind,pure,Pure.pure,List.length_cons,List.getElem?_cons_succ,
          Option.isSome_none,Option.isSome_some] at tail ⊢ <;> exact tail

theorem obstruction.iff {a : Deployment} {xs : List Request}
    (ok : direct a xs = true) (token : Address) (key : Nat) :
    obstruction a xs token key = none ↔ complete a xs = true := by
  rw [complete,ok,Bool.true_and,← inspect.full]
  unfold obstruction
  cases h : xs[(inspect a.entry xs).1.length]? <;> simp [h]

def Diagnosed (d : Option Deployment) (token : Address) (accepts : EVM.Input → Prop) (key : Nat) :=
  ∃ a, d = some a ∧ ∀ xs, direct a xs = true →
    ∃ qs k, inspect a.entry xs = (qs,k) ∧
      complete a (xs.take qs.length) = true ∧
      driveJournal a.entry (xs.take qs.length) = some (qs,k) ∧
      (∀ i, xs[qs.length]? = some i →
        obstruction a xs token key = some (qs.length,i.frame.owner,Region.sig (World.Pure.input i.frame),
          (project (i.credit k) token).current key) ∧
        (i.payable k → World.Execution.run (i.credit k) i.frame = none ∧
        (∃ z g, Coverage.Descendant (i.credit k) i.frame z g ∧ Calls.precompile g.codeAt = true) ∧
        (i.frame.owner = token → accepts (World.Pure.input i.frame) →
          (project (i.credit k) token).current key ≠ a.client.target.val)))

variable {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {groups : List (IR.Auto.Coverage.Group σ)}
    {pre : σ → EVM.Storage.State → Prop} {peers : Images} {txs : List Transaction}
    {roots : List Root} {providers : List Address} {books : List Book}
    {token : Address} {code : Bytes} {accepts : EVM.Input → Prop} {key : Nat} {field : σ → Nat} {sig : DSL.Signature}

private theorem foreign {j : State} {f : Frame}
    (known : ∀ addr, Coverage.accepts (j.ledger.code addr) = true)
    (stopped : World.Execution.run j f = none) :
    ∃ z g, Coverage.Descendant j f z g ∧ Calls.precompile g.codeAt = true := by
  apply Classical.byContradiction
  intro absent
  have covered : Coverage.Network j f := by
    intro z g node
    rw [node.images]
    exact ⟨known _,Bool.eq_false_iff.mpr (fun native => absent ⟨z,g,node,native⟩)⟩
  obtain ⟨_,ran⟩ := Coverage.network_total covered
  rw [stopped] at ran
  contradiction

/-- All payable direct calls to installed sites are either explained, including
    reverts and exceptional exits, or blocked by a real native frame.
    An accepted dynamic query addressing the verified client cannot block. -/
theorem probed
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (origins : BooksFromActivation init rt peers txs books)
    (query : QueriesFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots
      token code (Dynamic.Policy accepts key sig field))
    (checked : validated ((init,rt)::peers) txs = true) :
    Explained init rt plan ctor encode inv router ds groups pre peers txs roots providers books complete ∧
    Diagnosed (deploy ((init,rt)::peers) txs roots) token accepts key := by
  have installed := installedOfNetwork network (Bool.and_eq_true_iff.mp checked).1
  refine ⟨(automaticComplete installed).explain network origins,?_⟩
  obtain ⟨a,image⟩ := Option.isSome_iff_exists.mp installed
  obtain ⟨d,s,fee,found,made,all⟩ := network
  obtain ⟨d',s',fee',sameStart,created,policies⟩ := query
  cases Option.some.inj (found.symm.trans sameStart)
  rw [made] at created
  cases created
  refine ⟨a,image,?_⟩
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,made] at image
  split at image <;> try contradiction
  split at image <;> try contradiction
  cases Option.some.inj image
  let entry := Creation.activate d.request.addr rt s d.peers {}
  intro xs ok
  have inputs := direct.iff.mp ok
  generalize sample : inspect entry xs = pair
  obtain ⟨qs,k⟩ := pair
  obtain ⟨past,later,joined,ran,stop⟩ := inspect.sound sample
  have length : qs.length = past.length := by
    simpa only [List.length_map] using congrArg List.length (ServiceRoots.journalOrder ran)
  have take : xs.take qs.length = past := by rw [joined,length,List.take_left]
  have before := fun i m => inputs i (show i ∈ xs by rw [joined]; exact List.mem_append_left later m)
  have fit := ServiceRoots.Admits.of_run ran before
  refine ⟨qs,k,rfl,?_,by rw [take]; exact ran,?_⟩
  · rw [take]
    exact Bool.and_eq_true_iff.mpr ⟨direct.iff.mpr before,Option.isSome_iff_exists.mpr ⟨_,ran⟩⟩
  intro i next
  refine ⟨?_,fun paid => ?_⟩
  · unfold entry at sample
    simp only [obstruction,sample,next,bind,Option.bind,pure,Pure.pure]
  have stuck : World.Execution.run (i.credit k) i.frame = none := by
    rw [joined,length,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at next
    cases later with
    | nil => contradiction
    | cons j js => cases Option.some.inj next; exact stop _ _ rfl paid
  refine ⟨stuck,foreign ?_ stuck,?_⟩
  · obtain ⟨_,_,run,_,same,_⟩ := (all {}).2 past fit
    cases Option.some.inj (ran.symm.trans run)
    have known := checkedCode checked found (fun _ => rfl)
    intro addr
    rw [i.images,same]
    by_cases hit : addr = d.request.addr
    · simp only [Creation.activate,Opening.enter,hit,↓reduceIte]
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).1
    · simp only [Creation.activate,Opening.enter,ite_eq_right hit]; exact known _
  · intro own accepted addr
    obtain ⟨_,_,_,_,run,_,_,_,_,_,_,policy,_⟩ := policies {} past fit
    cases Option.some.inj (ran.symm.trans run)
    have codeAt := (inputs i (List.mem_of_getElem? next)).1.trans own
    obtain ⟨_,actual,_⟩ := policy i own codeAt accepted (by rw [own]; exact addr)
    rw [stuck] at actual
    contradiction

end FormalEVM.IR.Auto.Batch.JournalReplay
