import FormalEVM.IR.Auto.ServiceSlotAudits

/-! The installation plan may contain heterogeneous code. Every item remains
    eligible for direct calls and execution coverage. Only the designated
    roots have a source-level domain and result for this interface. -/
namespace FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
open World World.Execution Proof

variable {α : Type} {roots plan : List Bundle.Item} {j k : State} {check : Domain}
  {qs : List RecordedCall} {inputs : List Request} {d : Bundle.Item}

def allowedRoots (roots : List Bundle.Item) (allowed : Domain) : Domain :=
  fun u f => f.owner ∉ Bundle.sites roots ∨ allowed u f

theorem allowedRoots.sound {admit : State → Frame → Bool} {allowed : Domain}
    (domain : ∀ {k f}, admit k f = true → allowed k f)
    {k f} (pass : (!(Bundle.sites roots).contains f.owner || admit k f) = true) :
    allowedRoots roots allowed k f := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at pass
  exact pass.imp_right domain

/-- Specialize the per-address domain. The permissive branch vanishes at
    the protected owner, for both its direct entries and its callbacks. -/
theorem SlotPolicy.stableOnRoots {permits : Frame → Bool} {ready : EVM.Storage.State → Prop}
    {index : Address → α} {domain : α → Domain}
    (policy : SlotPolicy d.image (domain (index d.target)) ready permits)
    (root : d ∈ roots) (member : d ∈ plan) (seen : ServiceNetwork.Observed plan qs k)
    (played : driveJournal j inputs = some (qs,k)) (initial : ready (project j d.target))
    (fit : Admits plan (allowedRoots roots (fun u f => domain (index f.owner) u f)) check j inputs)
    (children : ChildInputs d.target (domain (index d.target)) permits qs)
    (pass : safeVisits d.target permits qs = true) : Stable d.target qs := by
  let atSite (a : Address) : Domain := fun u f => a ∉ Bundle.sites roots ∨ domain (index a) u f
  have atRoot : atSite d.target = domain (index d.target) := by
    funext u f
    simp [atSite,show d.target ∈ Bundle.sites roots from List.mem_map_of_mem root]
  exact SlotPolicy.stable (index := id) (domain := atSite) (d := d) (by simpa [atRoot] using policy)
    member seen played initial fit (by simpa [atRoot] using children) pass

namespace Interface
variable (spec : Interface α)

/-- The projection keeps only direct roots selected by address. It therefore
    recovers the full domain even though foreign inputs are unconstrained. -/
private theorem rootDomain (index : Address → α) {st last}
    (root : d ∈ roots) (record : Recorded d.image d.target
      (allowedRoots roots (fun u f => spec.allowed (index f.owner) u f)) st qs last) :
    Recorded d.image d.target (spec.allowed (index d.target)) st qs last := by
  induction record with
  | nil => exact .nil
  | cons own image domain same ran _ rest =>
    have member : d.target ∈ Bundle.sites roots := List.mem_map_of_mem root
    exact .cons own image (by simpa [allowedRoots,own,member] using domain) same ran rest

def RootAudits (roots plan : List Bundle.Item) (start : State) (test : Domain) : Prop :=
  ∀ index : Address → α, ∀ xs,
    Admits plan (allowedRoots roots (fun u f => spec.allowed (index f.owner) u f)) test start xs →
    ∃ calls finish, driveJournal start xs = some (calls,finish) ∧
      calls.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
      finish.ledger.code = start.ledger.code ∧ ServiceNetwork.Observed plan calls finish ∧
      (∀ q ∈ calls, Coverage.Network q.entry q.frame) ∧
      ∀ d ∈ roots, spec.valid (index d.target) → Independent d.target calls →
        ∃ last, spec.result (index d.target) d (selected d.target calls) last ∧
          finish.ledger.state.current d.target = last.current

theorem rootAudits (shared : Histories plan plan j check) (subset : roots ⊆ plan)
    (rules : ∀ d ∈ roots, spec.Rule d) : spec.RootAudits roots plan j check := by
  intro index xs fit
  obtain ⟨calls,k,ran,order,code,seen,covered,each⟩ := shared _ xs fit
  refine ⟨calls,k,ran,order,code,seen,fun q mem => (covered q mem).2,?_⟩
  intro item mem valid independent
  obtain ⟨last,record,slots⟩ := each item (subset mem) (independent.stable seen)
  exact ⟨last,rules item mem _ valid _ _ (spec.rootDomain index mem record),slots⟩

def RootAuditsWith (permits : Frame → Bool) (roots plan : List Bundle.Item)
    (start : State) (test : Domain) : Prop :=
  ∀ index : Address → α, ∀ xs,
    Admits plan (allowedRoots roots (fun u f => spec.allowed (index f.owner) u f)) test start xs →
    ∃ calls finish, driveJournal start xs = some (calls,finish) ∧
      ServiceNetwork.Observed plan calls finish ∧
      ∀ d ∈ roots, spec.valid (index d.target) →
        ChildInputs d.target (spec.allowed (index d.target)) permits calls →
        safeVisits d.target permits calls = true →
        ∃ last, spec.result (index d.target) d (selected d.target calls) last ∧
          finish.ledger.state.current d.target = last.current

theorem rootAuditsWith {permits : Frame → Bool}
    (audits : spec.RootAudits roots plan j check)
    (derive : ∀ {index : Address → α} {xs calls k} {d : Bundle.Item}, d ∈ roots →
      spec.valid (index d.target) →
      Admits plan (allowedRoots roots (fun u f => spec.allowed (index f.owner) u f)) check j xs →
      driveJournal j xs = some (calls,k) →
      ChildInputs d.target (spec.allowed (index d.target)) permits calls →
      safeVisits d.target permits calls = true → Stable d.target calls) :
    spec.RootAuditsWith permits roots plan j check := by
  intro index xs fit
  obtain ⟨calls,k,ran,_,_,observed,_,each⟩ := audits index xs fit
  refine ⟨calls,k,ran,observed,?_⟩
  intro item mem valid children pass
  exact each item mem valid (.inr (derive (index := index) mem valid fit ran children pass))

end Interface
end FormalEVM.IR.Auto.ServiceReplay.ServiceRoots
