import Hence.IR.Auto.Batch.AddressArguments
import Hence.IR.Auto.Batch.RoleNetwork

/-! Carry a source proof about address arguments through the very same
    scan that binds deployed images and accounts for peer state changes. -/

namespace Hence.IR.Auto.Batch.Timed
open EVM DSL.Fixed FrameProof Coverage World.Execution

/-- A direct child can use amounts and numeric indices freely. At every
    address position of its declared ABI it can only name the sender or
    recipient of the parent. The frame carries exactly this calldata. -/
def ParticipantFrame (roles : List (List Header)) (codes : List Bytes) (images : Remote.Images)
    (parent child : World.Frame) :=
  child.sender = parent.owner ∧ child.codeAt = child.owner ∧ child.value = 0 ∧
  ∃ targets req, Remote.pins images targets codes = true ∧ Routed roles targets req ∧ req.target = child.owner.val ∧
    req.method.accepts req.args = true ∧ child.data = Remote.calldata req ∧
    scopeArgs parent.sender.val parent.owner.val req.method.layout req.args

variable {roles : List (List Header)} {codes : List Bytes} {targets : List Nat}
    {images : Remote.Images} {parent : World.Frame} {j : State}

private def boundedPeers (roles : List (List Header)) (targets : List Nat) (c : Context) :
    Remote.EffectLaw := fun _ req _ _ o =>
  (Routed roles targets req ∧ localArguments c req) ∧ o.observed = []

private theorem frames {front last : List Observation}
    (path : Remote.Delivered (boundedPeers roles targets (Surface.message j parent))
      images parent.owner front last)
    (pinned : Remote.pins images targets codes = true)
    (start : ∀ x ∈ front, ParticipantFrame roles codes images parent x.frame) :
    ∀ x ∈ last, ParticipantFrame roles codes images parent x.frame := by
  induction path with
  | done => exact start
  | answered child valid _ response _ ih =>
    apply ih
    intro x m
    rcases List.mem_append.mp m with before | inside
    · exact start x before
    simp only [Remote.segment,response.2,List.mem_singleton] at inside
    subst x
    exact ⟨child.sender,child.direct,child.zero,_,_,pinned,response.1.1,
      child.target.trans (congrArg Fin.val child.direct),valid,child.abi,response.1.2⟩

/-- No success condition on either caller or callee. The checked peers
    have no further calls on the selected selectors. -/
theorem Certified.participantFrames {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode addrs : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {a b : σ} {o : Outcome}
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (routes : Routes roles addrs ds) (args : LocalArguments ds)
    (quiet : Remote.Services Remote.quiet roles codes)
    (step : StrictStep router ds groups encode j a parent o b)
    (pinned : Remote.pins j.ledger.code (addrs a) codes = true) :
    ∀ x ∈ o.observed, ParticipantFrame roles codes j.ledger.code parent x.frame := by
  have path := cert.scanStep (P := boundedPeers roles (addrs a) (Surface.message j parent)) step
    (allowed := fun r => Routed roles (addrs a) r ∧ localArguments (Surface.message j parent) r)
    (fun _ _ _ _ pair child valid ran => ⟨pair,(quiet.routed pinned pair.1 child valid ran).2⟩)
    (fun d mem => (routes d mem a _ _).both (args d mem a _ _))
  obtain ⟨_,scan,_⟩ := path
  exact frames scan.threaded.delivered pinned (by simp)

end Hence.IR.Auto.Batch.Timed
