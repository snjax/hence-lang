import FormalEVM.IR.Auto.Batch.History
import FormalEVM.IR.Auto.Batch.Replay

/-! Public facts about the fields selected by a successful creation. Prove
them directly on the source constructor and carry them to the same physical
deployment and constructor invocation used for the runtime histories. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open DSL.Fixed EVM World.Execution Coverage

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {left right : σ → Nat}

def Initially (ctor : Constructor σ) (claim : σ → Prop) :=
  ∀ r args a, invoke ctor r args = .done a → claim a

def DeployedApart (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (left right : σ → Nat) :=
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat},
    Creation.run (init ++ data) r = .created code s fee →
    code = rt ∧ ∃ a, invoke ctor r (decode plan.types.length data) = .done a ∧ left a ≠ right a

theorem Verified.deployedApart
    (cert : Verified init rt plan ctor encode inv)
    (apart : Initially ctor (fun a => left a ≠ right a)) :
    DeployedApart init rt plan ctor left right := by
  intro r data code s fee made
  obtain ⟨_,_,deployed,a,ok,_⟩ := cert.deployed made
  exact ⟨deployed,a,ok,apart _ _ _ ok⟩

theorem Certified.deployedApart
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (apart : Initially ctor (fun a => left a ≠ right a)) :
    DeployedApart init rt plan ctor left right :=
  cert.constructor.deployedApart apart

macro "verify_initial " ctor:ident " finish " close:tacticSeq : tactic =>
  `(tactic| (
    intro r args a h
    dsimp only [invoke, $ctor:ident, boot, applyArgs] at h
    try simp only [Bind.bind, Pure.pure, guardBind, bindIf, liftIf, Normalize.liftSome,
      Normalize.liftNone, Normalize.done, Normalize.failed, DSL.Checked.add] at h
    repeat' first | split at h | contradiction
    all_goals cases h
    all_goals ($close:tacticSeq)))

macro "verify_apart " ctor:ident : tactic =>
  `(tactic| verify_initial $ctor finish (first | assumption | (apply Ne.symm; assumption) | omega))

end FormalEVM.IR.Auto.Batch.Timed
