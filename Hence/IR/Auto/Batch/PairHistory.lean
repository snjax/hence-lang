import Hence.IR.Auto.Batch.PairTransition
import Hence.DSL.Fixed.Property

/-! Total execution from the creation image through any finite series of
direct invocations. The key separation and ABI-only peer obligations
remain visible in the theorem consumed by independent requests. -/
namespace Hence.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage
set_option maxHeartbeats 1400000

variable {guarded : Bool} {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {live : LP.Scope}
  {j : State} {addr : World.Address} {a : σ} {calls : List Invocation}

namespace PairHistory

def Linked (addr : World.Address) (images : Remote.Images) (code : Bytes)
    (ready : σ → Storage.State → Prop) (j : State) (a : σ) :=
  Online addr code ready j a ∧ j.ledger.code = images ∧ j.ledger.state.transient addr 0 = 0

private theorem projectPath {link : State → σ → Prop} {P : σ → Prop}
    {step : State → σ → World.Frame → Outcome → σ → Prop}
    {rs : List Outcome} {k : State} {b : σ}
    (path : Explains (fun t z => link t z ∧ P z) step calls j a rs k b) :
    Explains link step calls j a rs k b := by
  induction path with
  | nil h => exact .nil h.1
  | cons pre entry actual proof _ ih => exact .cons pre.1 entry.1 actual proof ih

/-- A persistent source invariant can restrict which external calls must be
supported. For instance, the provider addresses stay fixed from deployment. -/
theorem historyUnder {P : σ → Prop} (base : P a)
    (keep : ∀ {x y}, P x → DSL.Fixed.History ds x y → P y)
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (initial : Linked addr j.ledger.code code (Ready live slots pairs safe) j a)
    (native : World.Calls.precompile addr = false)
    (direct : ∀ i ∈ calls, Direct addr i.frame)
    (sep : LP.Separate live) (scope : ∀ i ∈ calls, Covers ds r w live i.frame)
    (world : SupportedSeries addr code (fun z t => Ready live slots pairs safe z t ∧ P z) ds gs j.ledger.code calls)
    (policy : guarded = false → localRows gs = true := by intro h; contradiction) :
    ∃ receipts final b, series calls j = some (receipts,final) ∧
      Explains (fun t z => Linked addr j.ledger.code code (Ready live slots pairs safe) t z ∧ P z)
        (ReceiptAt guarded p events slots pairs ds (groups gs r w)) calls j a receipts final b ∧
      Linked addr j.ledger.code code (Ready live slots pairs safe) final b ∧ P b := by
  apply explainSeries (allowed := fun f => ∃ i ∈ calls, i.frame = f) _ _ ⟨initial,base⟩
    (fun i hi => ⟨i,hi,rfl⟩)
  · exact fun ⟨h,pz⟩ _ => ⟨⟨⟨h.1.1,h.1.2.same rfl⟩,h.2.1,rfl⟩,pz⟩
  intro k z f input provided
  obtain ⟨h,pz⟩ := input
  obtain ⟨i,mem,rfl⟩ := provided
  obtain ⟨image,owner⟩ := direct i mem
  have pre : Ready live slots pairs safe z (project k i.frame.owner) := owner.symm ▸ h.1.2
  have ⟨classified,effect⟩ := dispatch (j := k) (f := i.frame) cert policy
    (fun _ busy => busy (owner.symm ▸ h.2.2))
    (image.symm ▸ h.1.1) (image.symm ▸ native) (image.trans owner.symm) pre (scope i mem)
  have peers : SupportedAt ds (groups gs r w) k z i.frame := by
    intro free depth d here hit ok access g member part foreign
    have regular : g ∈ gs := by
      simp only [groups,List.mem_cons] at member
      rcases member with rfl | rfl | regular
      · contradiction
      · contradiction
      exact regular
    exact world i mem ⟨h.1.1,h.1.2,pz⟩ h.2.1 free depth d here hit ok access g regular part foreign
  obtain ⟨o,actual⟩ := classified.existsReceipt peers
  obtain ⟨b,transition,post⟩ := close cert sep pre (effect o actual)
  have same := Remote.keepImages h.2.1 actual
  have pb : P b := keep pz (transition.advance .nil)
  refine ⟨o,b,actual,⟨actual,classified,transition⟩,⟨⟨?_,owner ▸ post⟩,same,?_⟩,pb⟩
  · rw [same,← h.2.1]; exact h.1.1
  cases transition with
  | abort _ back => rw [back]; exact h.2.2
  | commit _ _ _ _ _ _ _ _ _ release => rwa [owner] at release

theorem source {linked : State → σ → Prop} {receipts : List Outcome} {final : State} {b : σ}
    (path : Explains linked (ReceiptAt guarded p events slots pairs ds gs) calls j a receipts final b) :
    DSL.Fixed.History ds a b := by
  suffices ∀ start, DSL.Fixed.History ds start a → DSL.Fixed.History ds start b from this a .nil
  induction path with
  | nil => exact fun _ past => past
  | cons _ _ _ step _ ih => exact fun _ past => ih _ (step.transition.advance past)

def Total (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (guarded : Bool := true) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation) (live : LP.Scope),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, Direct request.addr i.frame) →
    LP.Separate live → (∀ i ∈ calls, Covers ds r w live i.frame) →
    SupportedSeries request.addr code (Ready live slots pairs safe) ds gs
      (fun a => if a = request.addr then code else peers.code a) calls →
    request.value = 0 ∧ plan.acceptsLength data.length ∧ runtime = code ∧
    ∃ a b receipts final, Timed.invoke ctor request (decode plan.types.length data) = .done a ∧
      Timed.Exact (slots a) s ∧ safe a ∧ pairs a = (fun _ _ => 0) ∧
      series calls (Creation.activate request.addr runtime s peers op) = some (receipts,final) ∧
      Explains (Linked request.addr (fun x => if x = request.addr then code else peers.code x)
        code (Ready live slots pairs safe)) (ReceiptAt guarded p events slots pairs ds (groups gs r w))
        calls (Creation.activate request.addr runtime s peers op) a receipts final b ∧
      Linked request.addr (fun x => if x = request.addr then code else peers.code x)
        code (Ready live slots pairs safe) final b ∧ DSL.Fixed.History ds a b

/-- Retain the canonical message for each committed call. Aborts preserve the opening state. -/
theorem Transition.advanceProperty {b start : σ} {o : Outcome} {f : World.Frame} (step : Transition events slots pairs ds j a f o b)
    (past : Property.History ds start a) : Property.History ds start b := by
  cases step with
  | abort => exact past
  | @commit d mem _ _ _ tr res path _ _ _ =>
    refine Property.History.next
      (xs := Surface.params d.header (World.Pure.input f))
      (locked := false) (static := false) (tr := tr) (ans := .success res) past mem (canonical j f) ?_
    unfold Remote.program at path
    cases h : d.header.accepts (Surface.params d.header (World.Pure.input f)) <;>
      simpa only [Endpoint.run,Endpoint.admit,h,Bool.not_true,Bool.not_false,
        Bool.false_or,Bool.false_and,Bool.false_eq_true,↓reduceIte] using path

theorem canonicalSource {b : σ} {linked : State → σ → Prop} {receipts : List Outcome} {final : State}
    {guarded : Bool} {p : Bucket.Plan} {gs : List (Group σ)} {calls : List Invocation}
    (path : Explains linked (ReceiptAt guarded p events slots pairs ds gs) calls j a receipts final b) :
    Property.History ds a b := by
  suffices ∀ start, Property.History ds start a → Property.History ds start b from this a .nil
  induction path with
  | nil => exact fun _ past => past
  | cons _ _ _ step _ ih => exact fun _ past => ih _ (step.transition.advanceProperty past)

def PropertyOutcome (code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (guarded : Bool)
    (P : Context → List Nat → σ → Prop)
    (request : Creation.Request) (data runtime : Bytes) (s : Storage.State)
    (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation) (live : LP.Scope) :=
    request.value = 0 ∧ plan.acceptsLength data.length ∧ runtime = code ∧
    ∃ a b receipts final, Timed.invoke ctor request (decode plan.types.length data) = .done a ∧
      Timed.Exact (slots a) s ∧ safe a ∧ pairs a = (fun _ _ => 0) ∧
      series calls (Creation.activate request.addr runtime s peers op) = some (receipts,final) ∧
      Explains (Linked request.addr (fun x => if x = request.addr then code else peers.code x)
        code (Ready live slots pairs safe)) (ReceiptAt guarded p events slots pairs ds (groups gs r w))
        calls (Creation.activate request.addr runtime s peers op) a receipts final b ∧
      Linked request.addr (fun x => if x = request.addr then code else peers.code x)
        code (Ready live slots pairs safe) final b ∧ Property.History ds a b ∧
      P ⟨request.sender.val,request.addr.val,request.now.val⟩ (decode plan.types.length data) b

/- A canonical history shares the states and execution path of the EVM certificate.
   The initiating amount, creator and deployment environment are available to P. -/
def PropertyResult (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (guarded : Bool)
    (P : Context → List Nat → σ → Prop) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation) (live : LP.Scope),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, Direct request.addr i.frame) →
    LP.Separate live → (∀ i ∈ calls, Covers ds r w live i.frame) →
    SupportedSeries request.addr code (Ready live slots pairs safe) ds gs
      (fun a => if a = request.addr then code else peers.code a) calls →
    PropertyOutcome code plan ctor slots pairs safe p events ds gs r w guarded P
      request data runtime s peers op calls live

def Properties (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (guarded : Bool := true) :=
  ∀ P : Context → List Nat → σ → Prop,
    (∀ c xs a b, c.Canonical → ctor.init c xs = .done a → Property.History ds a b → P c xs b) →
    PropertyResult boot code plan ctor slots pairs safe p events ds gs r w guarded P

theorem Total.properties {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {safe : σ → Prop} {p : Bucket.Plan} {gs : List (Group σ)} {r w : List Nat} {guarded : Bool}
    (total : Total boot code plan ctor slots pairs safe p events ds gs r w guarded) :
    Properties boot code plan ctor slots pairs safe p events ds gs r w guarded := by
  intro P kept request data runtime s fee peers op calls live deployed native direct sep scope world
  obtain ⟨value,len,img,a,b,receipts,final,start,exactSlots,good,zero,ran,path,last,_⟩ :=
    total peers op calls live deployed native direct sep scope world
  have hist := canonicalSource path
  exact ⟨value,len,img,a,b,receipts,final,start,exactSlots,good,zero,ran,path,last,hist,
    kept _ _ a b ⟨request.sender.isLt,request.addr.isLt,request.now.isLt⟩ start hist⟩

end PairHistory

theorem PairCertificate.totalAt
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → localRows gs = true) :
    PairHistory.Total boot code plan ctor slots pairs safe p events ds gs r w guarded := by
  intro request data runtime s fee peers op calls live deployed native direct sep scope world
  obtain ⟨empty,len,img,a,source,exactSlots,valid,good,zero⟩ := cert.installed.deployed deployed
  subst runtime
  obtain ⟨image,current⟩ := Creation.activated (addr := request.addr) (code := code)
    (s := s) (peers := peers) (opening := op)
  have ready : PairHistory.Ready live slots pairs safe a s :=
    ⟨PairState.Represents.initial exactSlots zero (cert.disjoint a),valid,good,
      by rw [zero]; exact fun _ _ => (by decide : 0 < modulus)⟩
  let start := Creation.activate request.addr code s peers op
  have initial : PairHistory.Linked request.addr start.ledger.code code
      (PairHistory.Ready live slots pairs safe) start a :=
    ⟨⟨image,ready.same current⟩,rfl,rfl⟩
  obtain ⟨receipts,final,b,ran,path,last,_⟩ :=
    PairHistory.historyUnder (P := fun _ => True) trivial (fun _ _ => trivial) cert initial native direct sep scope
      (fun i mem _ _ online => world i mem ⟨online.1,online.2.1⟩) policy
  exact ⟨empty,len,rfl,a,b,receipts,final,source,exactSlots,good,zero,ran,PairHistory.projectPath path,last,
    PairHistory.source path⟩

theorem PairCertificate.total
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w) :
    PairHistory.Total boot code plan ctor slots pairs safe p events ds gs r w :=
  cert.totalAt (by intro h; contradiction)

/-- Only the statically local profile may omit the transient check.
    A fresh creation and each transition establish freedom for the next entry. -/
theorem PairCertificate.localTotal
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w false)
    (onlyLocal : localRows gs = true) :
    PairHistory.Total boot code plan ctor slots pairs safe p events ds gs r w false :=
  cert.totalAt (fun _ => onlyLocal)

end Hence.IR.Auto.Batch
