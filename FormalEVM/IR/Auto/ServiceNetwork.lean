import FormalEVM.IR.Auto.ServiceExecution
import FormalEVM.IR.Auto.ServiceJournalPolicy
import FormalEVM.Proof.Bundle.Network

/-! Reuse a deployment certificate for arbitrary credited service requests.
    Only one installation is checked. The code map survives openings, nested
    calls, rollback and outer discard. A closed direct graph needs no child
    premise. Dynamic targets can use any installed image or empty code, but
    must still avoid native precompiles. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution Proof

attribute [local irreducible] run project

/-- Coverage at an installed root. The check is the remaining per-request
    obligation, independent of any supplied receipt or final state. -/
structure ServiceNetwork (d : Bundle.Item) (ds : List Bundle.Item) (j : State)
    (check : Domain) : Prop where
  root : d ∈ ds
  installed : Bundle.Installed ds j
  start : j.ledger.state.current d.target = d.post.current
  native : Calls.precompile d.target = false
  accepted : Coverage.accepts d.image = true
  cover : ∀ {k : State} {f : Frame}, k.ledger.code = j.ledger.code →
    f.codeAt = d.target → check k f → Coverage.Network k f

namespace ServiceNetwork
variable {sender : Address} {nonce : Nat} {l : Bundle.Ledger} {d : Bundle.Item}
  {ds : List Bundle.Item} {j k : State} {allowed check : Domain} {inputs : List Request}

/-- The scanner checks every actual image, including delegate targets and
    cycles. Addresses outside the linked deployment are unrestricted. -/
theorem direct (cert : Bundle.Certified sender nonce ds) (free : Bundle.Free l ds)
    (root : d ∈ ds) (closed : Bundle.Closed ds = true) :
    ServiceNetwork d ds (Bundle.result l ds) (fun _ _ => True) := by
  have dep := cert.deployed l free
  have member : (d.target,d.image) ∈ Bundle.images ds := List.mem_map_of_mem root
  have catalog := (Bool.and_eq_true_iff.mp closed).1
  refine ⟨root,dep.installed,(dep.state d root).2,cert.valid.native root,
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp catalog _ member)).1,?_⟩
  intro k f eq addr _
  apply Coverage.Direct.network closed
  · intro e mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact dep.installed.of_code eq x h
  · rw [addr]
    exact List.mem_map_of_mem member

/-- The additional images cover any nonempty code already in the ledger.
    On an initially empty chain this list can be empty. Installation and
    image coverage are required only once, not after every nested call. -/
theorem dynamic (cert : Bundle.Certified sender nonce ds) (free : Bundle.Free l ds)
    (root : d ∈ ds) {extra : List Bytes}
    (prior : ∀ a, a ∉ Bundle.sites ds → Coverage.Listed extra (l.code a))
    (checked : (ds.map Bundle.Item.image ++ extra).all Coverage.accepts = true) :
    ServiceNetwork d ds (Bundle.result l ds) Coverage.Ordinary := by
  have dep := cert.deployed l free
  refine ⟨root,dep.installed,(dep.state d root).2,cert.valid.native root,
    List.all_eq_true.mp checked _ (List.mem_append_left _ (List.mem_map_of_mem root)),?_⟩
  intro k f eq _ ordinary
  refine Coverage.Network.of_map checked ?_ ordinary
  intro a
  rw [eq]
  by_cases mem : a ∈ Bundle.sites ds
  · obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    rw [dep.installed x h]
    exact .inr (List.mem_append_left _ (List.mem_map_of_mem h))
  · rw [(dep.outside a mem).1]
    exact (prior a mem).imp_right (List.mem_append_right _)

/-- Carry only the immutable code map across the calls. No invariant on
    balances or child storage is introduced by the coverage pass. -/
theorem ready (net : ServiceNetwork d ds j check)
    (fit : Eligible d.target allowed check j inputs) :
    ReadyJournal d.target allowed j inputs := by
  suffices gen : ∀ k : State, k.ledger.code = j.ledger.code →
      Eligible d.target allowed check k inputs → ReadyJournal d.target allowed k inputs from
    gen j rfl fit
  clear fit
  induction inputs with
  | nil => intros; trivial
  | cons i rest ih =>
    rintro k eq ⟨funded,owner,target,domain,test,tail⟩
    exact ⟨funded,owner,target,domain,
      Coverage.network_children (net.cover ((i.images k).trans eq) target test),
      fun o ran => ih _ ((Request.installed ran).trans eq) (tail o ran)⟩

/-- For a direct graph and a state-independent domain, arbitrary zero-value
    requests can be admitted from their frames alone. -/
theorem freeCalls {owner : Address} (fit : ∀ i ∈ inputs, i.frame.value = 0 ∧
    i.frame.owner = owner ∧ i.frame.codeAt = owner ∧ ∀ k, allowed k i.frame) :
    Eligible owner allowed (fun _ _ => True) j inputs := by
  induction inputs generalizing j with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨zero,own,addr,ok⟩ := fit i (.head _)
    exact ⟨⟨by rw [zero]; exact Nat.zero_le _,fun _ => zero⟩,own,addr,ok _,trivial,
      fun _ _ => ih (fun _ h => fit _ (.tail _ h))⟩

/-- Existing Implements theorems may be applied to every actual execution
    at its code address. This covers children of failed and discarded calls. -/
def Observed (ds : List Bundle.Item) (qs : List RecordedCall) (final : State) : Prop :=
  Bundle.Installed ds final ∧ ∀ q ∈ qs, Bundle.Applies ds q.entry q.frame q.receipt ∧
    Watched (Bundle.Applies ds) q.entry (World.Execution.start q.entry q.frame) q.receipt

theorem observe {qs : List RecordedCall} (installed : Bundle.Installed ds j)
    (played : driveJournal j inputs = some (qs,k)) : Observed ds qs k := by
  induction inputs generalizing j qs with
  | nil =>
    simp only [driveJournal,Option.some.injEq,Prod.mk.injEq] at played
    obtain ⟨rfl,rfl⟩ := played
    exact ⟨installed,by simp⟩
  | cons i rest ih =>
    simp only [driveJournal,bind,Option.bind,pure,Pure.pure] at played
    split at played
    · contradiction
    split at played
    · contradiction
    next o ran =>
      dsimp only at played
      split at played
      · contradiction
      next result tail =>
        obtain ⟨_,_⟩ := result
        cases played
        obtain ⟨final,more⟩ := ih (installed.of_code (Request.installed ran)) tail
        have tree := watchRun (protect := Bundle.Applies ds)
          (fun eq exec => (installed.of_code eq).applies exec) (i.images j) ran
        refine ⟨final,?_⟩
        intro q mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact ⟨tree.1,tree.2.1⟩
        · exact more q mem

theorem recorded (net : ServiceNetwork d ds j check)
    (fit : Eligible d.target allowed check j inputs) :
    ∃ qs k last, driveJournal j inputs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = inputs.map (fun i => (i.frame,i.keep)) ∧
      Recorded d.image d.target allowed d.post qs last ∧
      k.ledger.state.current d.target = last.current ∧ Observed ds qs k := by
  obtain ⟨qs,k,last,ran,ordered,record,slots⟩ := driveJournal_total net.accepted net.start
    (net.installed d net.root) net.native (net.ready fit)
  exact ⟨qs,k,last,ran,ordered,record,slots,observe net.installed ran⟩

/-- The DSL certificate and all child inspectors use the same receipts
    computed from the installed state after the complete deployment. -/
theorem journal {base total p ready step s policy paid}
    (net : ServiceNetwork d ds j check)
    (history : JournalHistory d.init d.image base total p allowed ready step s policy paid)
    (creator : Nat) (budget : max base total + EVM.Deployment.accessFee d.access ≤ d.limit)
    (same : d.post.current = (EVM.Deployment.initial d.target.val d.access).current)
    (fit : Eligible d.target allowed check j inputs) :
    EVM.Deployment.run d.init creator d.target.val 0 d.limit d.access =
      .created d.image (EVM.Deployment.initial d.target.val d.access)
        (total + EVM.Deployment.accessFee d.access) ∧
    ∃ qs k t, driveJournal j inputs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = inputs.map (fun i => (i.frame,i.keep)) ∧
      Audit p ready step s qs t ∧ ready (project k d.target) t ∧
      (∀ q ∈ qs, Receipt p ready step policy paid q) ∧ Observed ds qs k := by
  obtain ⟨created,qs,k,t,ran,ordered,audit,final,receipts⟩ :=
    history creator d.target d.limit d.access j inputs budget (net.installed d net.root)
      net.native (net.start.trans same) (net.ready fit)
  exact ⟨created,qs,k,t,ran,ordered,audit,final,receipts,observe net.installed ran⟩

end ServiceNetwork

/-- Build the network from a generated CREATE plan. The goal selects a
    direct graph or a dynamic one. Dynamic plans here start with no code
    outside their own sites. Use ServiceNetwork.dynamic for a larger map. -/
macro "link_service " cert:term : tactic => `(tactic|
  (first
    | refine ServiceNetwork.direct $cert ?_ ?_ ?_
    | refine ServiceNetwork.dynamic $cert ?_ ?_ (extra := []) ?_ ?_
   · first | assumption | exact fun _ _ => ⟨rfl,rfl⟩
   · first | assumption | repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
   all_goals first | assumption | exact fun _ _ => .inl rfl | native_decide))

/-- Older surface certificates package the same four fields in a different
    structure. Preserve the order and the actual keep bit, including for
    discarded executions. The kernel checks the before/after projections. -/
def RecordedCall.pack {α : Type} (mk : State → Frame → Outcome → Bool → α) (q : RecordedCall) :=
  mk q.entry q.frame q.receipt q.keep

theorem Recorded.pack {α : Type} {body owner allowed st qs last}
    (record : Recorded body owner allowed st qs last)
    {mk : State → Frame → Outcome → Bool → α}
    {target : EVM.Storage.State → List α → EVM.Storage.State → Prop}
    (nil : ∀ {s}, target s [] s)
    (cons : ∀ {s : EVM.Storage.State} {q : RecordedCall} {tail z},
      q.frame.owner = owner → Installed body q.entry q.frame → allowed q.entry q.frame →
      q.before.current = s.current → run q.entry q.frame = some q.receipt →
      target q.after tail z → target s (q.pack mk :: tail) z) :
    target st (qs.map (RecordedCall.pack mk)) last := by
  induction record with
  | nil => exact nil
  | cons own img ok same ran _ ih => exact cons own img ok same ran ih

/-- Fold a service certificate into a nil/cons history. Only projections of
    the verified input facts may be used to fill the target admission test. -/
macro "repack_service " record:term : tactic => `(tactic|
  (refine Recorded.pack $record ?_ ?_
   · intros; constructor
   · intro _ _ _ _ own img domain same ran tail
     refine .cons ?_ same ran tail
     repeat' first
       | exact own
       | exact img.native
       | exact img.image
       | exact img.direct
       | exact domain
       | exact domain.1
       | exact domain.2
       | apply And.intro))

end FormalEVM.IR.Auto.ServiceReplay
