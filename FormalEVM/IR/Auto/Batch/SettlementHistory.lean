import FormalEVM.IR.Auto.Batch.HistoricalBalances
import FormalEVM.IR.Auto.Batch.RoleDialogue

/-! Transfer a per-method rule to the physical balances of each successful
call in a series. Each rule can use the contract's constructor state, the
ABI of the current frame, its exact transcript and the token effects. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof

namespace Calls

abbrev Property (σ : Type) := σ → State → World.Frame → Outcome → Prop

/-- The opening ledger for a frame is the previous receipt, regardless
of whether the current call opens a new transaction. -/
inductive Every (d : Endpoint σ) (p : State → World.Frame → Outcome → Prop) :
    State → List Invocation → List Outcome → Prop
  | nil {opening} : Every d p opening [] []
  | cons {opening} {i : Invocation} {rest} {o : Outcome} {receipts}
      (checked : Hit i.frame d → o.exit.success = true → p opening i.frame o)
      (tail : Every d p o.pending rest receipts) :
      Every d p opening (i :: rest) (o :: receipts)

def Paid (opening : State) (f : World.Frame) (o : Outcome) (images : Remote.Images)
    (vs : List Visit) := ForTracked f.owner images vs (fun token who =>
      FlowBalance f.owner token who (vs.map Visit.entryValue)
        (balance opening token who) (balance o.pending token who))

/-- A rule uses only selector uniqueness. The history certificate supplies
the storage-specific proof of execution for the selected endpoint. -/
def Rule (rt : Bytes) (router : Bucket.Plan) (ds : List (Endpoint σ)) (_groups : List (Group σ))
    (_encode : σ → List Nat) (_events : List Event) (targets : σ → List Nat) (codes : List Bytes)
    (d : Endpoint σ) (p : Property σ) : Prop :=
  d ∈ ds ∧ ((∃ rows, FixedEntry.Checked rt router (ds.map Endpoint.header) rows) →
  ∀ (a s : σ) (opening j : State) (f : World.Frame) (o : Outcome) (images : Remote.Images)
      (vs : List Visit), targets s = targets a → Remote.pins images (targets a) codes = true →
    Hit f d → (∃ e ∈ ds, Hit f e ∧ Allows f e ∧
      ∃ r, Dialogue.Shape (Remote.program e s j f) (vs.map Visit.entryValue) r) →
    Paid opening f o images vs → p a opening f o)

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}
    {p : Property σ} {d : Endpoint σ}

/-- Storage-specific dialogues need only preserve the target list and
supply a replay of the observed calls. The postcondition of that replay
may express updates to arbitrary storage layouts. -/
theorem Dialogues.everyOf {images : Remote.Images} {caller : World.Address}
    {opening j final : State} {a s b : σ} {calls : List Invocation}
    {receipts : List Outcome} {chunks : List (List Visit)}
    {link : State → σ → Prop} {step : State → σ → World.Frame → Outcome → σ → Prop}
    {observe : σ → State → World.Frame → Outcome → List Visit → Prop}
    (steps : Dialogues link step observe calls j s receipts final b chunks)
    (fixed : ∀ ⦃j s⦄, link j s → targets s = targets a)
    (replay : ∀ ⦃z t f o vs⦄, observe z t f o vs → ∃ post, Observed ds post z t f o vs)
    (balances : HistoricalBalances caller images opening receipts chunks)
    (direct : ∀ i ∈ calls, Direct caller i.frame)
    (pins : Remote.pins images (targets a) codes = true)
    (ordered : ∀ e ∈ ds, Dialogue.Ordered e)
    (routed : ∃ rows, FixedEntry.Checked rt router (ds.map Endpoint.header) rows)
    (rule : Rule rt router ds groups encode events targets codes d p) :
    Every d (p a) opening calls receipts := by
  induction steps generalizing opening with
  | nil => exact .nil
  | @cons i rest j s o next receipts final last vs chunks pre entry step observed _ ih =>
    refine .cons ?_ (ih balances.tail (fun i mem => direct i (.tail _ mem)))
    intro hit ok
    obtain ⟨_,seen⟩ := replay observed
    obtain ⟨e,mem,sel,allows,r,shape,_⟩ := seen.shapePost ordered ok
    refine rule.2 routed a s opening (i.enter j) i.frame o images vs (fixed entry) pins
      hit ⟨e,mem,sel,allows,r,shape⟩ ?_
    unfold Paid
    rw [(direct i List.mem_cons_self).2]
    exact balances.committed ok

theorem Dialogues.every {images : Remote.Images} {caller : World.Address}
    {opening j final : State} {a s b : σ} {calls : List Invocation}
    {receipts : List Outcome} {chunks : List (List Visit)}
    (steps : Dialogues (Online caller rt (fun z t => ready z t ∧ targets z = targets a))
      (StrictStep router ds groups encode) (Accepted ds encode) calls j s receipts final b chunks)
    (balances : HistoricalBalances caller images opening receipts chunks)
    (direct : ∀ i ∈ calls, Direct caller i.frame)
    (pins : Remote.pins images (targets a) codes = true)
    (ordered : ∀ e ∈ ds, Dialogue.Ordered e)
    (runtime : Complete rt router encode events ds groups)
    (rule : Rule rt router ds groups encode events targets codes d p) :
    Every d (p a) opening calls receipts :=
  steps.everyOf (fun _ _ h => h.2.2) (fun _ _ _ _ _ h => ⟨_,h⟩)
    balances direct pins ordered runtime.routed rule

/-- Scope and separation range over the actual accesses in the whole
series. No fresh assumptions about a peer are introduced at a later frame. -/
def Verified (p : Property σ) (d : Endpoint σ) (caller : World.Address)
    (base : World.Calls.Ledger Accounts) (calls : List Invocation) (a : σ)
    (receipts : List Outcome) (chunks : List (List Visit)) :=
  let rs := chunks.flatMap tokenCalls
  let ns := rs.map Request.target
  ∀ extra book,
    let observed := observers rs extra
    Aligned (listed ns) (scope caller rs observed) caller {ledger := base} book →
    Separated ns caller rs observed →
    Every d (p a) {ledger := base} calls receipts

end Calls

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}
    {p : Calls.Property σ} {d : Endpoint σ}

def SettlementHistory (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) (ds : List (Endpoint σ))
    (d : Endpoint σ) (p : Calls.Property σ) : Prop :=
  d ∈ ds ∧
  ∀ {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (init ++ data) r = .created code s fee →
    World.Calls.precompile r.addr = false →
    (∀ i ∈ calls, Direct r.addr i.frame) →
    (∀ a, invoke ctor r (decode plan.types.length data) = .done a →
      Remote.pins (fun b => if b = r.addr then rt else peers.code b) (targets a) codes = true) →
    ∃ receipts final, series calls (Creation.activate r.addr code s peers op) = some (receipts,final) ∧
      code = rt ∧ ∃ a chunks, invoke ctor r (decode plan.types.length data) = .done a ∧
        Calls.Sessions r.addr calls (Creation.activate r.addr code s peers op) receipts final chunks ∧
        Calls.Verified p d r.addr peers calls a receipts chunks

theorem Certified.settlements
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles codes) (ok : Calls.checkRoles roles codes = true)
    (ordered : ∀ e ∈ ds, Dialogue.Ordered e)
    (rule : Calls.Rule rt router ds groups encode events targets codes d p) :
    SettlementHistory init rt plan ctor targets codes ds d p := by
  refine ⟨rule.1,?_⟩
  intro r data code s fee peers op calls deployed native direct installed
  obtain ⟨receipts,final,series,rfl,a,b,chunks,source,sessions,steps,balances⟩ :=
    cert.dialogueSeries fixed routes serves ok peers op calls deployed native direct installed
  refine ⟨receipts,final,series,rfl,a,chunks,source,sessions,?_⟩
  unfold Calls.Verified
  intro rs ns extra book observed start sep
  obtain ⟨_,_,_,facts⟩ := balances extra book start sep
  exact steps.every (sessions.historical facts) direct (installed a source) ordered cert.runtime rule

end FormalEVM.IR.Auto.Batch.Timed
