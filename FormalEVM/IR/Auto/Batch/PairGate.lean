import FormalEVM.IR.Auto.Batch.PairProxyTotal

/-! A delegated implementation may call peers when callbacks to the storage
    owner encounter a certified gate. A supported frame gets an outcome. Every
    outcome, including a failure, preserves the reserved version word. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy.Model
open EVM World.Execution DSL.Fixed FrameProof Coverage PairHistory
open Proof.Account.Proxy

attribute [local irreducible] World.Execution.run eval World.Execution.drive

variable {σ : Type} {m : Model σ} {host : Bytes} {dest : Nat}
  {entries : List PairScope.Key} {live : LP.Scope} {j : State}
  {f : World.Frame} {a : σ}

/-- Support is needed only for existence of an outcome. Even without a
    peer registry the safety statement applies to every completed run. -/
def Protected (m : Model σ) (live : LP.Scope) (j : State) (f : World.Frame) (a : σ) :=
  (SupportedAt m.ds (groups m.gs m.r m.w) j a f → ∃ o, World.Execution.run j f = some o) ∧
  ∀ o, World.Execution.run j f = some o →
    ∃ b, Step m j f o a b ∧ tracks m live b (project o.pending f.owner) ∧
      (project o.pending f.owner).current tag = (project j f.owner).current tag

/-- The gate belongs to the address actually entered during reentrancy.
    A busy entry into a gated implementation is classified as a rejection. -/
theorem delegatedAt (checked : Verified m)
    (gate : Gate.Installed (j.ledger.code f.owner) dest)
    (policy : m.guarded = false → localRows m.gs = true)
    (sep : LP.Separate live) (reserved : Reserved live tag)
    (image : j.ledger.code f.codeAt = m.code) (native : World.Calls.precompile f.codeAt = false)
    (free : m.guarded = false → ¬ Gate.locked j f.owner)
    (pre : tracks m live a (project j f.owner))
    (scope : PairScope.keys m.ds m.r m.w f ⊆ entries)
    (domain : live = PairScope.scope entries) : Protected m live j f a := by
  obtain ⟨_,_,_,cert⟩ := checked
  obtain ⟨classified,effects⟩ := dispatchAt (j := j) (f := f) cert policy free
    image native (fun _ _ => ⟨_,gate⟩) pre (domain.symm ▸ PairScope.includes scope)
  refine ⟨classified.existsReceipt,fun o actual => ?_⟩
  have effect := effects o actual
  obtain ⟨b,change,post⟩ := PairHistory.close cert sep pre effect
  exact ⟨b,⟨actual,classified,change⟩,post,
    untouched (fun x => Nat.le_trans (cert.disjoint x) (by decide)) reserved effect⟩

/-- A generated package supplies the exact code of the host. The finite
    domain may include keys needed before or after this call. -/
def SafeHost (m : Model σ) (host : Bytes) : Prop :=
  ∀ {entries : List PairScope.Key} {j : State} {f : World.Frame} {a : σ},
    j.ledger.code f.owner = host → j.ledger.code f.codeAt = m.code →
    World.Calls.precompile f.codeAt = false →
    (m.guarded = false → ¬ Gate.locked j f.owner) →
    apart entries = true → PairScope.keys m.ds m.r m.w f ⊆ entries →
    tracks m (PairScope.scope entries) a (project j f.owner) →
    Protected m (PairScope.scope entries) j f a

theorem safeHost (checked : Verified m) (gate : Gate.Installed host dest)
    (policy : m.guarded = false → localRows m.gs = true) : SafeHost m host := by
  intro entries j f a owner image native free disjoint scope pre
  obtain ⟨reserved,separated⟩ := Bool.and_eq_true_iff.mp disjoint
  exact delegatedAt checked (owner.symm ▸ gate) policy (PairScope.separate separated)
    (protects.sound reserved) image native free pre scope rfl

end FormalEVM.IR.Auto.Batch.PairProxy.Model
