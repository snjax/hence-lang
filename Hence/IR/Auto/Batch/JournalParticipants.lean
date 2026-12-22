import Hence.IR.Auto.Batch.JournalRoutes
import Hence.IR.Auto.Batch.ParticipantFrames

/-! An entry-time bound on address arguments of every observed child of a
    non-provider root. Reconstruct the maximal direct prefix independently
    of the delivered sample, including discarded and reverted receipts. -/
namespace Hence.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay Proof ProjectReplay FrameProof
attribute [local irreducible] World.Execution.run Creation.run

def ParticipantFrames (dep : Option Deployment) (token : Address)
    (roles : List (List DSL.Fixed.Header)) (codes : List Bytes) :=
  ∀ a, dep = some a → ∀ xs, direct a xs = true →
    ∀ q ∈ (inspect a.entry xs).1, q.frame.owner ≠ token → ∀ x ∈ q.receipt.observed,
      Timed.ParticipantFrame roles codes a.entry.ledger.code q.frame x.frame

variable {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {groups : List (IR.Auto.Coverage.Group σ)}
    {pre : σ → EVM.Storage.State → Prop} {peers : Images} {txs : List Transaction}
    {roots : List Root} {token : Address} {events : List DSL.Fixed.Event} {codes : List Bytes}
    {accounted : Accounting} {roles : List (List DSL.Fixed.Header)}

theorem foreignParticipants {Scope : Type} {accepts : ExceptionSet} {c : Leaf.Catalog Scope}
    (cert : Timed.Certified init rt plan ctor encode inv router events ds groups pre)
    (fixed : DSL.Fixed.FixedPeers targets ds)
    (routes : DSL.Fixed.Routes roles targets ds) (args : DSL.Fixed.LocalArguments ds)
    (quiet : Remote.Services Remote.quiet roles codes)
    (active : FromActivation init rt plan ctor encode inv router ds groups pre targets codes accounted peers txs)
    (network : NetworkFromActivation init rt plan ctor encode inv router ds groups pre peers txs roots)
    (present : installed init rt peers txs token c = true)
    (others : localPeers roots token = true)
    (cover : Timed.NetworkRoles rt pre targets codes)
    (exposed : access init rt peers txs roots = true)
    (ordinary : ∀ f : Frame, f.owner = token → f.codeAt = f.owner → ¬ accepts (Pure.input f) →
      ∃ r ∈ roots, r.permits f) :
    ParticipantFrames (deploy ((init,rt)::peers) txs roots) token roles codes := by
  have checked := (foreignChecks (check := Timed.ParticipantFrame roles codes) cert fixed
    (fun _ _ _ _ _ step pinned _ => cert.participantFrames routes args quiet step pinned)
    active network present others cover exposed ordinary).1
  intro a deployed xs directAll
  generalize seen : inspect a.entry xs = pair
  obtain ⟨qs,k⟩ := pair
  obtain ⟨past,later,joined,ran,_⟩ := inspect.sound seen
  rw [joined,direct,List.all_append] at directAll
  have inputs : direct a past = true := (Bool.and_eq_true_iff.mp directAll).1
  exact checked a deployed past qs k inputs
    (ServiceRoots.Admits.of_run ran (direct.iff.mp inputs)) ran

end Hence.IR.Auto.Batch.JournalReplay
