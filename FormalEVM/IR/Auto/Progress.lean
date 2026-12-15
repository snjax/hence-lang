import FormalEVM.IR.Auto.StrictHistory

/-! Lookup by checked ABI row. Only the group indices and modes enter the
computable policy. The router's selector uniqueness proves that they refer
to the selected method, regardless of the order of the group proofs. -/
namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 800000

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {events : List Event} {encode : σ → List Nat} {gs : List (Group σ)}
    {ready : σ → Storage.State → Prop} {idx : Nat} {g : Group σ}
    {a b : σ} {j final : State} {f : World.Frame} {o : Outcome}
    {d : Endpoint σ} {r : DSL.Fixed.Result σ}

/-- Available to local reads in all contexts, to local writes in mutable
contexts. A remote group cannot acquire a local gas guarantee. -/
def eligible (gs : List (Group σ)) (idx : Nat) (static : Bool) :=
  gs.any (fun g => g.indices.contains idx) &&
    gs.all (fun g => !g.indices.contains idx ||
      (!g.mode.calls && (!g.mode.localWrite || !static)))

/-- A per-row policy excludes conflicting group evidence, even when
    several groups mention the same index. -/
def onlyMode (gs : List (Group σ)) (idx : Nat) (ok : Mode σ → Bool) :=
  gs.any (fun g => g.indices.contains idx) &&
    gs.all (fun g => !g.indices.contains idx || ok g.mode)

/-- The child calls all use the checked STATICCALL convention.
    The parent method may itself be a write. -/
def remoteEligible (gs : List (Group σ)) (idx : Nat) :=
  onlyMode gs idx fun | .remote _ => true | _ => false

/-- Guarded writes that may mix strict static reads and mutable CALLs. -/
def sequenceEligible (gs : List (Group σ)) (idx : Nat) :=
  onlyMode gs idx fun | .sequence _ => true | _ => false

private theorem lookup {α β γ : Type} {xs : List α} {x : α} {ids : List Nat}
    {f : α → β} {tag : β → γ} (hin : ((xs.map f).map tag).Nodup)
    (row : xs[idx]? = some x) (member : x ∈ pick xs ids) : idx ∈ ids := by
  obtain ⟨k,kin,eq⟩ := List.mem_filterMap.mp member
  have mapped : ((xs.map f).map tag)[idx]? = some (tag (f x)) := by simp [row]
  have same : idx = k := (hin.getElem?_inj (List.getElem?_eq_some_iff.mp mapped).choose).mp
    (mapped.trans (by simp [eq]))
  exact same.symm ▸ kin

theorem Complete.eligibleGroup (ok : Complete c p encode events ds gs)
    (row : ds[idx]? = some d) (policy : eligible gs idx f.readOnly = true)
    (group : g ∈ gs) (member : d ∈ pick ds g.indices) :
    g.mode.calls = false ∧ (g.mode.localWrite = false ∨ f.readOnly = false) := by
  obtain ⟨_,router⟩ := ok.routed
  have kin := lookup router.distinct row member
  simp only [eligible,Bool.and_eq_true,List.all_eq_true] at policy
  have each := policy.2 g group
  simpa [kin] using each

private theorem Complete.policy {test : Mode σ → Bool} (ok : Complete c p encode events ds gs)
    (row : ds[idx]? = some d) (policy : onlyMode gs idx test = true)
    (group : g ∈ gs) (member : d ∈ pick ds g.indices) :
    test g.mode = true := by
  obtain ⟨_,router⟩ := ok.routed
  have kin := lookup router.distinct row member
  simp only [onlyMode,Bool.and_eq_true,List.all_eq_true] at policy
  simpa [kin] using policy.2 g group

theorem Complete.remoteGroup (ok : Complete c p encode events ds gs)
    (row : ds[idx]? = some d) (policy : remoteEligible gs idx = true)
    (group : g ∈ gs) (member : d ∈ pick ds g.indices) :
    ∃ inv, g.mode = .remote inv := by
  have each := ok.policy row policy group member
  cases h : g.mode <;> simp [h] at each ⊢

theorem Complete.sequenceGroup (ok : Complete c p encode events ds gs)
    (row : ds[idx]? = some d) (policy : sequenceEligible gs idx = true)
    (group : g ∈ gs) (member : d ∈ pick ds g.indices) :
    ∃ inv, g.mode = .sequence inv := by
  have each := ok.policy row policy group member
  cases h : g.mode <;> simp [h] at each ⊢

/-- This can be used before executing the selected method. The certificate
    includes budgets at which an unsupported child makes execution partial. -/
theorem Complete.remoteReceipt (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (image : j.ledger.code f.codeAt = c)
    (native : World.Calls.precompile f.codeAt = false) (direct : f.codeAt = f.owner)
    (initial : ready a (project j f.owner)) (free : ¬Gate.locked j f.owner)
    (row : ds[idx]? = some d) (hit : Hit f d) (allow : Allows f d)
    (policy : remoteEligible gs idx = true) :
    Remote.PricedReceipt j f (!d.header.view)
      (Remote.Agrees encode d.header (project j f.owner)) (Remote.program d a j f) := by
  obtain ⟨g,group,member,checked⟩ :=
    ok.checked supply image native direct initial free (List.mem_of_getElem? row) hit allow
  obtain ⟨_,mode⟩ := ok.remoteGroup row policy group member
  rw [mode] at checked
  exact checked

theorem Complete.sequenceReceipt (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (image : j.ledger.code f.codeAt = c)
    (native : World.Calls.precompile f.codeAt = false) (direct : f.codeAt = f.owner)
    (initial : ready a (project j f.owner)) (free : ¬Gate.locked j f.owner)
    (row : ds[idx]? = some d) (hit : Hit f d) (allow : Allows f d)
    (policy : sequenceEligible gs idx = true) :
    Remote.Sequence.PricedReceipt j f
      (Remote.Sequence.Agrees encode d.header (project j f.owner)) (Remote.program d a j f) := by
  obtain ⟨g,group,member,checked⟩ :=
    ok.checked supply image native direct initial free (List.mem_of_getElem? row) hit allow
  obtain ⟨_,mode⟩ := ok.sequenceGroup row policy group member
  rw [mode] at checked
  exact checked

theorem StrictStep.selected (h : StrictStep p ds gs encode j a f o b)
    (ok : Complete c p encode events ds gs)
    (free : ¬Gate.locked j f.owner) (mem : d ∈ ds) (hit : Hit f d) (allow : Allows f d) :
    ∃ g ∈ gs, d ∈ pick ds g.indices ∧ Checked encode d a j f g.mode := by
  cases h.classified with
  | busy => contradiction
  | unknown _ miss _ => exact False.elim (miss d mem hit)
  | malformed _ other sig bad _ =>
    cases ok.unique mem other (hit.symm.trans sig)
    contradiction
  | @selected _ _ other sig _ g group member checked =>
    cases ok.unique mem other (hit.symm.trans sig)
    exact ⟨g,group,member,checked⟩

/-- Extract a schedule for all budgets from one step of a history.
    Its child executions are indexed by the gas actually forwarded. -/
theorem StrictStep.remoteReceipt (h : StrictStep p ds gs encode j a f o b)
    (ok : Complete c p encode events ds gs)
    (free : ¬Gate.locked j f.owner) (row : ds[idx]? = some d)
    (hit : Hit f d) (allow : Allows f d) (policy : remoteEligible gs idx = true) :
    Remote.PricedReceipt j f (!d.header.view)
      (Remote.Agrees encode d.header (project j f.owner)) (Remote.program d a j f) := by
  obtain ⟨g,group,member,checked⟩ := h.selected ok free (List.mem_of_getElem? row) hit allow
  obtain ⟨_,mode⟩ := ok.remoteGroup row policy group member
  rw [mode] at checked
  exact checked

theorem StrictStep.sequenceReceipt (h : StrictStep p ds gs encode j a f o b)
    (ok : Complete c p encode events ds gs)
    (free : ¬Gate.locked j f.owner) (row : ds[idx]? = some d)
    (hit : Hit f d) (allow : Allows f d) (policy : sequenceEligible gs idx = true) :
    Remote.Sequence.PricedReceipt j f
      (Remote.Sequence.Agrees encode d.header (project j f.owner)) (Remote.program d a j f) := by
  obtain ⟨g,group,member,checked⟩ := h.selected ok free (List.mem_of_getElem? row) hit allow
  obtain ⟨_,mode⟩ := ok.sequenceGroup row policy group member
  rw [mode] at checked
  exact checked

theorem StrictStep.remoteException (h : StrictStep p ds gs encode j a f o b)
    (ok : Complete c p encode events ds gs)
    (free : ¬Gate.locked j f.owner) (row : ds[idx]? = some d)
    (hit : Hit f d) (allow : Allows f d) (policy : remoteEligible gs idx = true) :
    o.exit = .exception ↔ (d.header.view = false ∧ f.readOnly = true) ∨
      Remote.Short j f (!d.header.view) (fun gas => run j {f with gas}) f.gas := by
  have cert := h.remoteReceipt ok free row hit allow policy
  constructor
  · intro ex
    simpa only [Bool.not_eq_true'] using cert.exception h.actual ex
  · rintro (⟨write,static⟩ | short)
    · rw [write] at cert
      rcases cert.tariff with ⟨_,_,fail⟩ | schedule
      · cases Option.some.inj (h.actual.symm.trans (fail f.gas))
        rfl
      · simp [static] at schedule
    · obtain ⟨_,ran⟩ := short.exhausts
      cases Option.some.inj (h.actual.symm.trans ran)
      rfl

theorem StrictStep.sequenceException (h : StrictStep p ds gs encode j a f o b)
    (ok : Complete c p encode events ds gs)
    (free : ¬Gate.locked j f.owner) (row : ds[idx]? = some d)
    (hit : Hit f d) (allow : Allows f d) (policy : sequenceEligible gs idx = true) :
    o.exit = .exception ↔ f.readOnly = true ∨
      Remote.Sequence.Short j f j (fun gas => run j {f with gas}) f.gas := by
  have cert := h.sequenceReceipt ok free row hit allow policy
  refine ⟨cert.exception h.actual,?_⟩
  rintro (static | short)
  · rcases cert.tariff with ⟨_,fail⟩ | ⟨rw,_⟩
    · cases Option.some.inj (h.actual.symm.trans (fail f.gas))
      rfl
    · simp [static] at rw
  · obtain ⟨_,ran⟩ := short.exhausts
    cases Option.some.inj (h.actual.symm.trans ran)
    rfl

/-- Independent of the budget at which the certificate is requested. -/
theorem Complete.progress (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (image : j.ledger.code f.codeAt = c)
    (native : World.Calls.precompile f.codeAt = false) (direct : f.codeAt = f.owner)
    (initial : ready a (project j f.owner)) (free : ¬Gate.locked j f.owner)
    (row : ds[idx]? = some d) (hit : Hit f d) (allow : Allows f d)
    (policy : eligible gs idx f.readOnly = true)
    (done : Remote.program d a j f = .done r) :
    ∃ t cost need, Charge j f t (.returned (payload r.values)) cost need := by
  obtain ⟨g,group,member,checked⟩ :=
    ok.checked supply image native direct initial free (List.mem_of_getElem? row) hit allow
  obtain ⟨internal,write⟩ := ok.eligibleGroup row policy group member
  exact checked.progress internal write done

/-- Even an exceptional local receipt on a source-successful call establishes
a concrete threshold at which retrying the same frame will succeed. -/
theorem StrictStep.progress (h : StrictStep p ds gs encode j a f o b)
    (ok : Complete c p encode events ds gs)
    (free : ¬Gate.locked j f.owner) (row : ds[idx]? = some d)
    (hit : Hit f d) (allow : Allows f d) (policy : eligible gs idx f.readOnly = true)
    (done : Remote.program d a j f = .done r) :
    ∃ t cost need, Charge j f t (.returned (payload r.values)) cost need ∧
      ((f.gas < need ∧ o = ⟨j,.exception,0,[]⟩) ∨
       (need ≤ f.gas ∧ o = ⟨t,.returned (payload r.values),f.gas-cost,[]⟩)) := by
  obtain ⟨g,group,member,checked⟩ := h.selected ok free (List.mem_of_getElem? row) hit allow
  obtain ⟨internal,write⟩ := ok.eligibleGroup row policy group member
  obtain ⟨t,cost,need,bill⟩ := checked.progress internal write done
  exact ⟨t,cost,need,bill,bill.current h.actual⟩

/-- Forget only the extra failure evidence when applying a source invariant. -/
theorem projectStrict {linked : State → σ → Prop}
    {calls : List Invocation} {receipts : List Outcome}
    (h : Explains linked (StrictStep p ds gs encode) calls j a receipts final b) :
    Explains linked (Step ds encode) calls j a receipts final b := by
  induction h with
  | nil pre => exact .nil pre
  | cons pre entry ran step _ ih => exact .cons pre entry ran step.step ih

end FormalEVM.IR.Auto.Coverage
