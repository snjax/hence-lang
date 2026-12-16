import FormalEVM.IR.Auto.Batch.RoleEffects
import FormalEVM.World.CodeObservations

/-! Check whole images and use the client's proved routing table for
    dynamic targets. A child may contain calls elsewhere, provided no
    selector in its role reaches them. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed World.Execution

/-- Every peer is covered at all instruction boundaries. The second
    condition excludes grandchildren, either globally, or just on the
    selectors that the caller can actually request. -/
def networkPeers : List (List Header) → List Bytes → Bool
  | [], [] => true
  | hs :: rs, c :: cs =>
    (World.Execution.Coverage.accepts c &&
      (World.Execution.Coverage.localOnly c || Local.checkIndexed hs c)) && networkPeers rs cs
  | _, _ => false

def networkChecks (rt : Bytes) (roles : List (List Header)) (codes : List Bytes) :=
  World.Execution.Coverage.accepts rt && networkPeers roles codes

def quiet : EffectLaw := fun _ _ j f o =>
  World.Execution.Coverage.accepts (j.ledger.code f.codeAt) = true ∧ o.observed = []

private theorem quietService {hs : List Header} {c : Bytes}
    (ok : (World.Execution.Coverage.accepts c &&
      (World.Execution.Coverage.localOnly c || Local.checkIndexed hs c)) = true) :
    Service quiet hs c := by
  obtain ⟨accepted,head⟩ := (Bool.and_eq_true _ _).mp ok
  intro images caller req j f o used child native loaded _ ran
  have image : j.ledger.code f.codeAt = c := by rw [child.imagesEq,loaded]
  refine ⟨by rwa [image],?_⟩
  rcases (Bool.or_eq_true _ _).mp head with scanned | selected
  · exact World.Execution.Coverage.local_quiet scanned image ran
  have tag : Region.sig (World.Pure.input f) = methodID req.method.canonical := by
    simp only [Region.sig, World.Pure.input, child.abi, calldata, Proof.Inline.read_prefix, read_write]
    exact Nat.mod_eq_of_lt (methodID_lt _)
  have good : (localRun j f).1 ≠ .unsupported := by
    unfold localRun
    rw [image]
    exact Local.tagged selected (List.mem_map.mpr ⟨_,used,tag.symm⟩)
  rw [run_storage native good, observe] at ran
  cases h : (localRun j f).1 <;> rw [h] at ran <;> cases ran <;> rfl

theorem networkPeers.sound {roles : List (List Header)} {codes : List Bytes}
    (ok : networkPeers roles codes = true) : Supplies roles codes ∧ Services quiet roles codes := by
  induction codes generalizing roles with
  | nil => cases roles <;> simp_all [networkPeers, Supplies, Services]
  | cons c cs ih =>
    cases roles with
    | nil => contradiction
    | cons hs rs =>
      obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
      obtain ⟨supplied,services⟩ := ih tail
      refine ⟨⟨?_,supplied⟩,quietService head,services⟩
      rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp head).2 with scanned | selected
      · exact Local.servesAll (TotalImage.scanned scanned)
      · exact Local.indexed selected

theorem Delivered.covered {images : Images} {caller : World.Address} {front last : List Observation}
    (d : Delivered quiet images caller front last)
    (start : ∀ x ∈ front, World.Execution.Coverage.accepts (images x.frame.codeAt) = true) :
    ∀ x ∈ last, World.Execution.Coverage.accepts (images x.frame.codeAt) = true := by
  induction d with
  | done => exact start
  | answered child _ _ response _ ih =>
    apply ih
    intro x mem
    rcases List.mem_append.mp mem with before | inside
    · exact start x before
    simp only [segment,response.2,List.mem_singleton] at inside
    subst x
    rw [← child.imagesEq]
    exact response.1

end FormalEVM.IR.Auto.FrameProof.Remote

namespace FormalEVM.IR.Auto.Batch.Timed
open EVM DSL.Fixed FrameProof Coverage
variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}

/-- All frames reachable from any direct invocation at an online client,
    including out-of-gas and reverted executions. No claim about invoking
    arbitrary selectors of a peer independently of that client. -/
def NetworkRoles (rt : Bytes) (ready : σ → Storage.State → Prop) (targets : σ → List Nat)
    (codes : List Bytes) : Prop :=
  ∀ ⦃addr j a f⦄, Online addr rt ready j a → World.Calls.precompile addr = false → Direct addr f →
    Remote.pins j.ledger.code (targets a) codes = true → World.Execution.Coverage.Network j f

theorem Certified.network (v : Certified init rt plan ctor encode inv router events ds groups ready)
    (routes : Routes roles targets ds) (checked : Remote.networkChecks rt roles codes = true) :
    NetworkRoles rt ready targets codes := by
  intro addr j a f online native direct pin
  obtain ⟨body,peer⟩ := (Bool.and_eq_true _ _).mp checked
  obtain ⟨ok,services⟩ := Remote.networkPeers.sound peer
  have image : j.ledger.code f.codeAt = rt := direct.1.symm ▸ online.1
  have supported : SupportedAt ds groups j a f := by
    intro _ _ d mem _ _ _ _ _ _ _
    have used : (Remote.program d a j f).Requests (Routed roles (targets a)) := routes d mem a _ _
    exact used.weaken (fun _ h => Remote.servesRouted ok pin h)
  obtain ⟨o,actual⟩ := (v.runtime.classify v.supplied image (by rw [direct.1,native])
    (direct.1.trans direct.2.symm) (a := a) (by rw [direct.2]; exact online.2)).existsReceipt supported
  obtain ⟨b,step,_⟩ := v.runtime.strictNext v.supplied v.closed online direct actual
  exact World.Execution.Coverage.Network.of_observed actual (by rwa [image])
    ((v.boundRoles routes services step pin).covered (by simp))

end FormalEVM.IR.Auto.Batch.Timed
