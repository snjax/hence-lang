import FormalEVM.IR.Auto.Remote.Total
import FormalEVM.IR.Auto.Batch.Total

/-! Lift ABI-level world completeness to all dispatch cases and histories.
Only admitted, unlocked, externally calling methods need a peer certificate.
The caller can discharge these obligations by a finite peer registry. -/
namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof

variable {guarded : Bool} {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {events : List Event} {encode : σ → List Nat} {gs : List (Group σ)}
    {ready : σ → Storage.State → Prop} {addr : World.Address}
    {d : Endpoint σ} {mode : Mode σ} {a : σ} {j : State} {f : World.Frame}
    {calls : List Invocation} {images : Remote.Images}

/-- Obligations are scoped to the selected ABI row and the groups that can
reach foreign code. At the EVM depth limit all requests are declined locally. -/
def ForRequests (ds : List (Endpoint σ)) (gs : List (Group σ)) (j : State)
    (a : σ) (f : World.Frame) (P : Request → Prop) : Prop :=
  ¬ Gate.locked j f.owner → j.depth+1 ≤ 1024 →
  ∀ d ∈ ds, Hit f d → Allows f d → (d.header.view = true ∨ f.readOnly = false) →
  ∀ g ∈ gs, d ∈ pick ds g.indices → g.mode.calls = true →
    (Remote.program d a j f).Requests P

abbrev SupportedAt (ds : List (Endpoint σ)) (gs : List (Group σ))
    (j : State) (a : σ) (f : World.Frame) :=
  ForRequests ds gs j a f (Remote.Supported j.ledger.code f.owner)

theorem Checked.existsReceipt (h : Checked encode d a j f mode)
    (world : mode.calls = true → j.depth+1 ≤ 1024 →
      (d.header.view = true ∨ f.readOnly = false) →
      (Remote.program d a j f).Requests (Remote.Supported j.ledger.code f.owner)) :
    ∃ o, run j f = some o := by
  cases mode with
  | remote =>
    rcases (Remote.PricedReceipt.tariff h) with ⟨_,_,abort⟩ | ⟨allow,_⟩
    · exact ⟨_,abort f.gas⟩
    · exact ((Remote.PricedReceipt.receipt h) f.gas).totalAtDepth
        (fun depth => world rfl depth (by simpa using allow))
  | sequence =>
    rcases (Remote.Sequence.PricedReceipt.tariff h) with ⟨_,abort⟩ | ⟨rw,_⟩
    · exact ⟨_,abort f.gas⟩
    · exact ((Remote.Sequence.PricedReceipt.receipt h) f.gas).totalAtDepth
        (fun depth => world rfl depth (.inr rw))
  | _ => exact (h.metered rfl).existsReceipt

theorem Classification.existsReceipt (h : Classification p ds gs encode j a f guarded)
    (world : SupportedAt ds gs j a f) : ∃ o, run j f = some o := by
  cases h with
  | busy _ bill | unknown _ _ bill | malformed _ _ _ _ bill => exact bill.existsReceipt
  | selected free mem hit allowed group member checked =>
    exact checked.existsReceipt fun active depth access =>
      world free depth _ mem hit allowed access _ group member active

/-- Reclassify at the requested gas so that a static violation, whose local
certificate concerns the current frame, also applies to this budget. -/
theorem Complete.receipts (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (image : j.ledger.code f.codeAt = c)
    (native : World.Calls.precompile f.codeAt = false) (direct : f.codeAt = f.owner)
    (initial : ready a (project j f.owner)) (world : SupportedAt ds gs j a f) (gas : Nat) :
    ∃ o, run j {f with gas} = some o :=
  (ok.classify (f := {f with gas}) supply image native direct initial).existsReceipt world

/-- The obligation ranges over the actual top-level requests and states
satisfying the invariant. The entire code map is pinned across transactions. -/
def SupportedSeries (addr : World.Address) (c : Bytes) (ready : σ → Storage.State → Prop)
    (ds : List (Endpoint σ)) (gs : List (Group σ)) (images : Remote.Images)
    (calls : List Invocation) : Prop :=
  ∀ i ∈ calls, ∀ ⦃j a⦄, Online addr c ready j a → j.ledger.code = images →
    SupportedAt ds gs j a i.frame

theorem SupportedSeries.ofRegistry {peers : List World.Address}
    (registry : Remote.Registry images peers)
    (targets : ∀ i ∈ calls, ∀ ⦃j a⦄, Online addr c ready j a → j.ledger.code = images →
      ForRequests ds gs j a i.frame (fun r => r.target ∈ peers.map Fin.val)) :
    SupportedSeries addr c ready ds gs images calls := by
  intro i mem j a online same free depth d here hit valid allow g group member active
  rw [same]
  exact registry.supported
    (targets i mem online same free depth d here hit valid allow g group member active)

/-- Discharge the source-side obligations once per table, then resolve the
policy against the installed world for every possible online state. -/
theorem SupportedSeries.ofDependencies {policy : σ → Request → Prop}
    (uses : Dependencies policy ds)
    (covered : ∀ i ∈ calls, ∀ ⦃j a⦄, Online addr c ready j a → j.ledger.code = images →
      ∀ req, policy a req → Remote.Supported images i.frame.owner req) :
    SupportedSeries addr c ready ds gs images calls := by
  intro i mem j a online same free depth d here hit valid allow g group member active
  rw [same]
  exact (uses d here a (Surface.message j i.frame)
    (Surface.params d.header (World.Pure.input i.frame))).weaken (covered i mem online same)

theorem SupportedSeries.ofFixedPeers {peers : List World.Address}
    (registry : Remote.Registry images peers)
    (uses : Dependencies (fun _ r => r.target ∈ peers.map Fin.val) ds) :
    SupportedSeries addr c ready ds gs images calls := by
  apply SupportedSeries.ofRegistry registry
  intro i mem j a online same free depth d here hit valid allow g group member active
  exact uses d here a (Surface.message j i.frame) (Surface.params d.header (World.Pure.input i.frame))

theorem Complete.totalHistory (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (closed : Closed ready encode ds)
    (initial : Online addr c ready j a) (native : World.Calls.precompile addr = false)
    (direct : ∀ i ∈ calls, Direct addr i.frame)
    (world : SupportedSeries addr c ready ds gs j.ledger.code calls) :
    ∃ receipts final b, series calls j = some (receipts,final) ∧
      Explains (Online addr c ready) (StrictStep p ds gs encode) calls j a receipts final b ∧
      Online addr c ready final b ∧ final.ledger.code = j.ledger.code := by
  obtain ⟨receipts,final,_,ran,_,_,same⟩ := explainSeries
    (linked := fun k z => Online addr c ready k z ∧ k.ledger.code = j.ledger.code)
    (step := StrictStep p ds gs encode)
    (allowed := fun f => ∃ i ∈ calls, i.frame = f)
    (fun h _ => ⟨⟨h.1.1,closed.openTxn h.1.2 rfl⟩,h.2⟩) (by
      intro k z f h provided
      obtain ⟨i,mem,rfl⟩ := provided
      have own := direct i mem
      obtain ⟨o,actual⟩ := ok.receipts (j := k) (f := i.frame) supply
        (own.1.symm ▸ h.1.1) (own.1.symm ▸ native) (own.1.trans own.2.symm)
        (own.2.symm ▸ h.1.2) (world i mem h.1 h.2) i.frame.gas
      obtain ⟨b,step,post⟩ := ok.strictNext supply closed h.1 own actual
      exact ⟨o,b,actual,step,post,Remote.keepImages h.2 actual⟩)
    (j := j) (z := a) (calls := calls) ⟨initial,rfl⟩ (fun i hi => ⟨i,hi,rfl⟩)
  obtain ⟨b,steps,post⟩ := ok.strictHistory supply closed initial direct ran
  exact ⟨receipts,final,b,ran,steps,post,same⟩

end FormalEVM.IR.Auto.Coverage
