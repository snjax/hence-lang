import FormalEVM.IR.Auto.Batch.PairMixedUpgrade
import FormalEVM.IR.Auto.Batch.PairMixedResults

/-! Advance the very same token book over two series separated by a
client code replacement. The provider origin and scope cover both series. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls PairHistory
set_option maxHeartbeats 1200000

variable {σ : Type} {boot code replacement : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat} {P : Remote.EffectLaw}
    {guarded : Bool} {book : σ → Nat → Nat} {base : Nat} {qs : List PairScope.Request}

/-- Both segments can come from any two implementations with different
state and method types. Use the same effects as in MixedUpgrade. -/
def ThroughUpgrade (guarded : Bool) (boot code : Bytes)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (ds : List (Endpoint σ)) (r w : List Nat) (base : Nat) (book : σ → Nat → Nat)
    (qs : List PairScope.Request) (replacement : Bytes) (P : Remote.EffectLaw) : Prop :=
  ∀ ⦃α β : Type⦄ ⦃l : State → α → Prop⦄ ⦃l' : State → β → Prop⦄
      ⦃t : State → α → World.Frame → Outcome → α → Prop⦄
      ⦃t' : State → β → World.Frame → Outcome → β → Prop⦄
      ⦃u : α → State → World.Frame → Outcome → List Calls.Visit → Prop⦄
      ⦃u' : β → State → World.Frame → Outcome → List Calls.Visit → Prop⦄
      ⦃caller calls j receipts prior chunks calls' receipts' final chunks'⦄ (op : Opening),
    let resumed := replaceImage caller replacement prior op
    let visits := chunks ++ chunks'
    let roots := calls ++ calls'
    let active := involved caller roots visits
    let keys := PairScope.scope (PairScope.collect ds r w (qs.map PairScope.probe))
    let live : World.Address → LP.Scope := fun x =>
      if j.ledger.code x = code then keys else fun _ _ => True
    let entry := AtEntry guarded code slots pairs safe caller
    Interleave P caller l t u calls j receipts prior chunks →
    prior.ledger.code = j.ledger.code →
    Interleave P caller l' t' u' calls' resumed receipts' final chunks' →
    (guarded = false → ∀ x, j.ledger.state.transient x 0 = 0) →
    ((mixedScopedProvider boot code ds r w base book safe qs).source roots).setup caller j visits →
    ∃ start mid last,
      entry j.ledger.code active live j start ∧
      entry j.ledger.code active live prior mid ∧
      entry resumed.ledger.code active live resumed mid ∧
      entry resumed.ledger.code active live final last ∧
      Archive caller j.ledger.code code base j receipts chunks ∧
      directTokenHistory code ds base book safe caller j calls receipts ∧
      Archive caller resumed.ledger.code code base resumed receipts' chunks' ∧
      directTokenHistory code ds base book safe caller resumed calls' receipts'

theorem throughUpgrade
    (empty : σ) (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (noPeers : IR.Auto.Coverage.NoPeers ds gs)
    (policy : guarded = false → localRows gs = true)
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (std : Standard book ds) (layout : Physical book slots base) (checked : PairScope.VisitScope ds r w qs)
    (different : replacement ≠ code) :
    ThroughUpgrade guarded boot code slots pairs safe ds r w base book qs replacement P := by
  intro α β l l' t t' u u' caller calls j receipts prior chunks calls' receipts' final chunks' op
    resumed visits roots active keys live entry left fixed right free setup
  obtain ⟨sep,origin,pool,direct⟩ := scopedInputs checked setup
  obtain ⟨_,start,_⟩ := initialBooks empty cert noPeers policy free sep origin
  obtain ⟨mid,before,_,first⟩ := left.account cert policy acts std layout sep rfl start
    (fun vs h => pool vs (List.mem_append_left _ h)) (fun i h => direct i (List.mem_append_left _ h))
  have agree : ∀ x, resumed.ledger.code x = code → j.ledger.code x = code := by
    intro x image
    change (if x = caller then replacement else prior.ledger.code x) = code at image
    rw [fixed] at image
    split at image
    · exact False.elim (different image)
    exact image
  have restart : entry resumed.ledger.code active live resumed mid := by
    intro x seen image
    obtain ⟨away,_,ready⟩ := before x seen (agree x image)
    exact ⟨away,fun _ => rfl,ready.same rfl⟩
  obtain ⟨_,last,_,second⟩ := right.account cert policy acts std layout
    (fun x h => sep x (agree x h)) rfl restart
    (fun vs h => pool vs (List.mem_append_right _ h)) (fun i h => direct i (List.mem_append_right _ h))
  exact ⟨_,_,_,start,before,restart,last,first.1,first.2,second⟩

end FormalEVM.IR.Auto.Batch.Asset
