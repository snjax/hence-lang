import FormalEVM.IR.Auto.Batch.GuardedUniversal
import FormalEVM.IR.Auto.Batch.Roles
import FormalEVM.IR.Auto.Registry

/-! A single check of the provider images covers both versions, including
    reply-dependent requests. No trace or preselected set of calldata. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World World.Execution DSL.Fixed FrameProof Coverage Proof.Account.Proxy
  ServiceReplay PairHistory

variable {α β : Type} {left : Model α} {right : Model β} {z : Sum α β}
  {extend : α → β} {d : Config} {j : State} {f : World.Frame}
  {t₁ : α → List Nat} {t₂ : β → List Nat} {origin : α}
  {roles : List (List DSL.Fixed.Header)} {codes : List EVM.Bytes}

private theorem routedAt {ds : List (Endpoint α)} {gs : List (Group α)} {a : α}
    (routes : Routes roles t₁ ds) (supply : Remote.Supplies roles codes)
    (loaded : Remote.pins j.ledger.code (t₁ a) codes = true) :
    SupportedAt ds gs j a f := by
  intro _ _ m mem _ _ _ _ _ _ _
  exact (routes m mem a (Surface.message j f)
    (Surface.params m.header (World.Pure.input f))).weaken
      (fun _ used => Remote.servesRouted supply loaded used)

structure RoutedUpgrade (left : Model α) (right : Model β) (extend : α → β)
    (t₁ : α → List Nat) (t₂ : β → List Nat)
    (roles : List (List DSL.Fixed.Header)) (codes : List EVM.Bytes) : Prop where
  earlier : FixedPeers t₁ left.ds
  first : Routes roles t₁ left.ds
  later : FixedPeers t₂ right.ds
  second : Routes roles t₂ right.ds
  retain : ∀ a, t₂ (extend a) = t₁ a
  supply : Remote.Supplies roles codes

theorem RoutedUpgrade.ready (h : RoutedUpgrade left right extend t₁ t₂ roles codes)
    (loaded : Remote.pins j.ledger.code (t₁ origin) codes = true)
    (past : Source left right extend origin z) :
    Ready left right d j f z := by
  intro _ _
  have pins : Remote.pins (ticket d j (charged f)).entry.ledger.code (t₁ origin) codes = true :=
    loaded
  cases z with
  | inl a =>
    have same : t₁ a = t₁ origin := (h.earlier.stable origin).history rfl past
    exact routedAt h.first h.supply (by rw [same]; exact pins)
  | inr b =>
    obtain ⟨a,pre,post⟩ := past
    have same : t₂ b = t₁ origin := ((h.later.stable (extend a)).history rfl post).trans
      ((h.retain a).trans ((h.earlier.stable origin).history rfl pre))
    exact routedAt h.second h.supply (by rw [same]; exact pins)

theorem RoutedUpgrade.series (h : RoutedUpgrade left right extend t₁ t₂ roles codes)
    (loaded : Remote.pins j.ledger.code (t₁ origin) codes = true)
    {addr : World.Address} {entries : List PairScope.Key} {xs : List ServiceReplay.Request} :
    ReadySeries left right extend d addr entries j xs origin := by
  intro _ i _ _ k z _ _ code past _
  exact h.ready (by rw [i.images,code]; exact loaded) past

/-- No premise about individual child calls is left to the deployer. The
    constructor selects peer addresses whose images are checked once after
    activation, before the first operation. -/
def GuardedProject (d : Config) (wrapper : EVM.Bytes) (plan : Timed.Plan)
    (ctor : Constructor α) (left : Model α) (right : Model β) (extend : α → β)
    (targets : α → List Nat) (codes : List EVM.Bytes) : Prop :=
  ∀ (req : Creation.Request) (data rt : EVM.Bytes) (s : Storage.State) (fee : Nat)
    (peers : World.Calls.Ledger Accounts),
    let j := Creation.activate req.addr rt s peers {}
    Creation.run (wrapper ++ data) req = .created rt s fee →
    Implementations d req.addr left.code right.code peers →
    rt = d.gatedRuntime ∧ ∃ a, Timed.invoke ctor req (decode plan.types.length data) = .done a ∧
      Timed.Exact (left.slots a) s ∧
      (Remote.pins j.ledger.code (targets a) codes = true →
      ∀ xs, LocalRequests req.addr j xs → apart (mixedKeys req.addr left right xs) = true →
        GatedExecutes left right extend d req.addr (mixedKeys req.addr left right xs) j xs (.inl a))

theorem GuardedMixed.project {wrapper : EVM.Bytes} {plan : Timed.Plan} {ctor : Constructor α}
    (h : GuardedMixed d wrapper plan ctor left right extend)
    (routes : RoutedUpgrade left right extend t₁ t₂ roles codes) :
    GuardedProject d wrapper plan ctor left right extend t₁ codes := by
  intro req data rt s fee peers j created code
  obtain ⟨image,a,src,slots,run⟩ := h req data rt s fee peers created code
  refine ⟨image,a,src,slots,?_⟩
  intro pins xs input ok
  exact run xs input ok (routes.series pins)

end FormalEVM.IR.Auto.Batch.PairProxy
