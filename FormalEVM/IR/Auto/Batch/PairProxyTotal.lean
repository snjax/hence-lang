import FormalEVM.IR.Auto.Batch.PairProxyWidth

/-! A proxy theorem quantified over inputs, not supplied executions.
    Locality, return widths and the finite storage domain are checked before
    execution. Neither a selected version nor a child result is supplied. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World.Execution DSL.Fixed FrameProof Coverage PairHistory
open Proof.Account.Proxy ServiceReplay ProxyJournal

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
attribute [local irreducible] World.Execution.run eval World.Execution.drive

variable {σ α β : Type} {d : Config} {j : State} {f : World.Frame} {m : Model σ}
  {a : σ} {entries : List PairScope.Key} {v : Bool}
  {left : Model α} {right : Model β} {extend : α → β} {z : Sum α β}
  {addr : World.Address} {xs : List ServiceReplay.Request}

-- Keep calldata projection independent of the proxy's gas calculation.
theorem Model.keys_child (m : Model σ) (d : Config) (j : State) (f : World.Frame) :
    PairScope.keys m.ds m.r m.w (child d j f) = PairScope.keys m.ds m.r m.w f := by
  have copied (x : World.Address) (gas : Nat) :
      PairScope.keys m.ds m.r m.w {f with codeAt := x, gas} = PairScope.keys m.ds m.r m.w f := by
    rfl
  exact copied _ _

private theorem admissible (cert : m.Verified) (localCode : m.compatible = true)
    (small : Replies m.ds) (reserved : Reserved (PairScope.scope entries) tag)
    (bit : (project j f.owner).current tag = v.toNat)
    (ready : m.tracks (PairScope.scope entries) a (project j f.owner))
    (image : j.ledger.code (if v then d.second else d.first) = m.code)
    (native : World.Calls.precompile (if v then d.second else d.first) = false)
    (free : ¬Gate.locked j f.owner)
    (keys : PairScope.keys m.ds m.r m.w f ⊆ entries) :
    ∃ r, route d j f = some r ∧ unchanged j f r = true := by
  unfold route
  split
  · exact ⟨.admin,rfl,rfl⟩
  split
  · exact ⟨.short,rfl,rfl⟩
  split
  · exact ⟨.deep,rfl,rfl⟩
  obtain ⟨img,nat,unlocked,start⟩ :=
    childEntry (v := v) (d := d) (j := j) (f := f) bit ready image native free
  obtain ⟨_,_,_,checked⟩ := cert
  have rows := (Bool.and_eq_true_iff.mp localCode).1
  have scope : PairScope.keys m.ds m.r m.w (child d j f) ⊆ entries := by
    rw [m.keys_child]; exact keys
  obtain ⟨classify,effects⟩ := dispatchIn (j := (ticket d j f).entry) (f := child d j f)
    checked (fun _ => rows) (fun _ => unlocked) img nat (.inr rows) start (PairScope.includes scope)
  obtain ⟨o,ran,size⟩ := small.run rows classify
  have width := Nat.le_trans size d.width_ge
  have slot := untouched (fun x => Nat.le_trans (checked.disjoint x) (by decide))
    reserved (effects o ran)
  rw [child_owner] at slot
  exact ⟨.delegated o,by rw [ran]; exact ite_eq_left width,
    beq_iff_eq.mpr (slot.trans (congrFun (starts d j f) tag))⟩

/-- No hidden call obligations. The lookup keys depend on the caller,
    call value and bytes only, even when the proxy changes code or gas. -/
def Supports (left : Model α) (right : Model β) (entries : List PairScope.Key)
    (f : World.Frame) : Prop :=
  PairScope.keys left.ds left.r left.w f ⊆ entries ∧
    PairScope.keys right.ds right.r right.w f ⊆ entries

def Inputs (addr : World.Address) (left : Model α) (right : Model β)
    (entries : List PairScope.Key) (xs : List ServiceReplay.Request) : Prop :=
  ∀ i ∈ xs, i.free ∧ i.opening.isSome = true ∧ Direct addr i.frame ∧
    Supports left right entries i.frame

private theorem clean {i : ServiceReplay.Request} (fresh : i.opening.isSome = true) :
    ¬ Gate.locked (i.credit j) i.frame.owner := by
  cases e : i.opening with
  | none => rw [e] at fresh; contradiction
  | some opening =>
    unfold Gate.locked ServiceReplay.Request.credit World.Calls.Ledger.transfer
    dsimp only
    split <;> simp [ServiceReplay.Request.before,Invocation.enter,e,Opening.enter]

theorem Checked.input (h : Checked left right extend entries)
    (small : Replies left.ds ∧ Replies right.ds)
    (code : checkImages d f.owner left.code right.code j = true)
    (direct : f.codeAt = f.owner) (free : ¬Gate.locked j f.owner)
    (keys : Supports left right entries f)
    (initial : Tracks left right (PairScope.scope entries) z (project j f.owner)) :
    Installed d.runtime j f ∧ Admitted d left.code right.code j f ∧
    ∃ o, World.Execution.run j f = some o := by
  simp only [checkImages,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq] at code
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨first,second⟩,diff⟩,host⟩,one⟩,two⟩,img⟩,v1⟩,v2⟩ := code
  have routeOk : ∃ r, route d j f = some r ∧ unchanged j f r = true := by
    cases z with
    | inl a =>
      exact admissible (d := d) (f := f) (j := j) (v := false) h.earlier h.compatible.1 small.1 h.reserved
        initial.1 initial.2 v1 one free keys.1
    | inr b =>
      exact admissible (d := d) (f := f) (j := j) (v := true) h.later h.compatible.2 small.2 h.reserved
        initial.1 initial.2 v2 two free keys.2
  have installed : Installed d.runtime j f := ⟨direct,direct.symm ▸ img,direct.symm ▸ host⟩
  refine ⟨installed, ⟨v1,v2,one,two,first,second,diff,free,routeOk⟩,?_⟩
  obtain ⟨r,routed,_⟩ := routeOk
  exact ⟨_,runs installed.image installed.native routed⟩

/-- The administrator's branch is specified in both directions, including
    attempts after a successful upgrade and attempts discarded by the caller. -/
def Controlled (d : Config) (qs : List RecordedCall) : Prop :=
  ∀ q ∈ qs, EVM.read 4 q.frame.data = Proof.Account.Proxy.selector →
    (q.receipt.exit.success = true ↔ MayUpgrade d q.frame ∧
      adminNeed q.entry q.frame ≤ q.frame.gas)

/-- The state at the migration boundary is the one reached by the committed
    prefix. Failed and discarded requests do not contribute a source step. -/
def Source (left : Model α) (right : Model β) (extend : α → β)
    (origin : α) : Sum α β → Prop
  | .inl a => DSL.Fixed.History left.ds origin a
  | .inr b => ∃ a, DSL.Fixed.History left.ds origin a ∧ DSL.Fixed.History right.ds (extend a) b

theorem Change.advance {origin : α} {q : RecordedCall} {u : Sum α β}
    (step : Change left right extend d q z u) (past : Source left right extend origin z) :
    Source left right extend origin u := by
  cases step with
  | failed => exact past
  | admin =>
    cases z with
    | inl a => exact ⟨a,past,.nil⟩
    | inr b => exact past
  | earlier route =>
    obtain ⟨_,_,_,receipt⟩ := route
    exact receipt.transition.advance past
  | later route =>
    obtain ⟨_,_,_,receipt⟩ := route
    obtain ⟨before,path,tail⟩ := past
    exact ⟨before,path,receipt.transition.advance tail⟩

def Executes (left : Model α) (right : Model β) (extend : α → β) (d : Config)
    (addr : World.Address) (entries : List PairScope.Key)
    (j : State) (xs : List ServiceReplay.Request) (z : Sum α β) : Prop :=
  ∃ qs k last, driveJournal j xs = some (qs,k) ∧
    qs.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
    Controlled d qs ∧ Audit left right extend d (PairScope.scope entries) z qs last ∧
    Tracks left right (PairScope.scope entries) last (project k addr) ∧
    ∀ origin, Source left right extend origin z → Source left right extend origin last

theorem Checked.total (h : Checked left right extend entries)
    (small : Replies left.ds ∧ Replies right.ds)
    (code : checkImages d addr left.code right.code j = true)
    (inputs : Inputs addr left right entries xs)
    (initial : Tracks left right (PairScope.scope entries) z (project j addr)) :
    Executes left right extend d addr entries j xs z := by
  induction xs generalizing j z with
  | nil => exact ⟨[],j,z,rfl,rfl,by simp [Controlled],.nil,initial,fun _ past => past⟩
  | cons i xs ih =>
    obtain ⟨free,fresh,⟨image,owner⟩,keys⟩ := inputs i (.head _)
    have start : Tracks left right (PairScope.scope entries) z (project (i.credit j) i.frame.owner) :=
      initial.same (by simp only [project,i.slots,owner])
    have code' : checkImages d i.frame.owner left.code right.code (i.credit j) = true := by
      unfold checkImages
      rw [i.images,owner]
      exact code
    obtain ⟨installed,admit,o,ran⟩ :=
      h.input small code' (image.trans owner.symm) (clean fresh) keys start
    have scope : Supports left right entries (child d (i.credit j) i.frame) := by
      unfold Supports
      rw [left.keys_child, right.keys_child]
      exact keys
    obtain ⟨u,step,post⟩ := h.next (q := i.record j o) installed admit ran scope start
    have after : Tracks left right (PairScope.scope entries)
        (if (i.record j o).keep then u else z) (i.record j o).after := by
      split
      next keep => rwa [settled (q := i.record j o) ran keep]
      next drop => rw [RecordedCall.after,ite_eq_right drop]; exact start
    have codeNext : checkImages d addr left.code right.code (i.settle j o) = true := by
      unfold checkImages
      rw [ServiceReplay.Request.installed ran]
      exact code
    have nextTracks := after.same (t := project (i.settle j o) addr) (by rw [i.stored,owner]; rfl)
    obtain ⟨qs,k,last,played,order,control,path,endReady,source⟩ :=
      ih codeNext (fun _ mem => inputs _ (.tail _ mem)) nextTracks
    refine ⟨i.record j o :: qs,k,last,?_,?_,?_,.cons start step post path,endReady,?_⟩
    · simp only [driveJournal,free.payable j,not_true_eq_false,ite_false,ran,bind,
        Option.bind,played,pure,Pure.pure]
    · exact congrArg (List.cons (i.frame,i.keep)) order
    · intro q mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact authorized (q := i.record j o) installed ran
      · exact control q tail
    · intro origin past
      apply source origin
      split
      · exact step.advance past
      · exact past

/-- The key footprint is computed from both ABIs and the inputs alone.
    The check does not consult receipts, depend on ordering, or require
    a global injectivity axiom for the hash used to store allowances. -/
def footprint (left : Model α) (right : Model β) (xs : List ServiceReplay.Request) :=
  xs.flatMap fun i => PairScope.keys left.ds left.r left.w i.frame ++
    PairScope.keys right.ds right.r right.w i.frame

def apart (entries : List PairScope.Key) :=
  protects entries tag && PairScope.check (fun k => LP.limit k.1 k.2) entries

def Requests (addr : World.Address) (xs : List ServiceReplay.Request) :=
  ∀ i ∈ xs, i.free ∧ i.opening.isSome = true ∧ Direct addr i.frame

theorem Requests.inputs (left : Model α) (right : Model β) (ok : Requests addr xs) :
    Inputs addr left right (footprint left right xs) xs := by
  intro i mem
  obtain ⟨free,fresh,direct⟩ := ok _ mem
  exact ⟨free,fresh,direct,
    fun _ key => List.mem_flatMap.mpr ⟨i,mem,List.mem_append_left _ key⟩,
    fun _ key => List.mem_flatMap.mpr ⟨i,mem,List.mem_append_right _ key⟩⟩

/-- Only the two implementation images and ordinary distinct sites are
    supplied. The code at the new proxy address comes from Creation.run. -/
def Implementations (d : Config) (addr : World.Address) (first second : Bytes)
    (peers : World.Calls.Ledger Accounts) : Prop :=
  addr ≠ d.first ∧ addr ≠ d.second ∧ d.first ≠ d.second ∧
  World.Calls.precompile addr = false ∧ World.Calls.precompile d.first = false ∧
  World.Calls.precompile d.second = false ∧
  peers.code d.first = first ∧ peers.code d.second = second

theorem Implementations.activate {peers : World.Calls.Ledger Accounts} {first second rt : Bytes}
    {s : Storage.State} (h : Implementations d addr first second peers) (img : rt = d.runtime) :
    checkImages d addr first second (Creation.activate addr rt s peers {}) = true := by
  obtain ⟨one,two,both,a,b,c,firstCode,secondCode⟩ := h
  simp only [checkImages,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨one,two⟩,both⟩,a⟩,b⟩,c⟩,Creation.activated.1.trans img⟩,
    (Creation.others one.symm).1.trans firstCode⟩,(Creation.others two.symm).1.trans secondCode⟩

/-- No sample calldata, journal, supplied state alignment or selected
    migration boundary. Each successful creation starts at version zero. -/
def Universal (d : Config) (wrapper : Bytes) (plan : Timed.Plan) (ctor : Constructor α)
    (left : Model α) (right : Model β) (extend : α → β) : Prop :=
  ∀ (req : Creation.Request) (data rt : Bytes) (s : Storage.State) (fee : Nat)
    (peers : World.Calls.Ledger Accounts),
    let j := Creation.activate req.addr rt s peers {}
    Creation.run (wrapper ++ data) req = .created rt s fee →
    Implementations d req.addr left.code right.code peers →
    rt = d.runtime ∧ ∃ a, Timed.invoke ctor req (decode plan.types.length data) = .done a ∧
      Timed.Exact (left.slots a) s ∧
      ∀ xs, Requests req.addr xs → apart (footprint left right xs) = true →
        Executes left right extend d req.addr (footprint left right xs) j xs (.inl a)

theorem Checked.universal {wrapper : Bytes} {plan : Timed.Plan} {ctor : Constructor α}
    (h : Checked left right extend entries)
    (installed : Timed.Verified wrapper d.runtime plan ctor left.slots
      (fun a => left.safe a ∧ left.pairs a = fun _ _ => 0))
    (small : Replies left.ds ∧ Replies right.ds) :
    Universal d wrapper plan ctor left right extend := by
  intro req data rt s fee peers j created code
  obtain ⟨_,_,img,a,source,exactSlots,valid,good,zero⟩ := installed.deployed created
  refine ⟨img,a,source,exactSlots,?_⟩
  intro xs requests ok
  let ks := footprint left right xs
  obtain ⟨reserved,separated⟩ := Bool.and_eq_true_iff.mp ok
  have context : Checked left right extend ks :=
    { h with sep := PairScope.separate separated, reserved := protects.sound reserved }
  refine context.total small (code.activate img) (requests.inputs left right) ?_
  obtain ⟨_,_,_,cert⟩ := h.earlier
  have before : Tracks left right (PairScope.scope ks) (.inl a) s := by
    refine ⟨?_, PairState.Represents.initial exactSlots zero (cert.disjoint a),valid,good,?_⟩
    · unfold Timed.Exact at exactSlots
      rw [exactSlots,overlay,List.getElem?_eq_none (Nat.le_trans (cert.disjoint a) (by decide))]
      rfl
    · rw [zero]; exact fun _ _ => (by decide : 0 < modulus)
  exact before.same Creation.activated.2

end FormalEVM.IR.Auto.Batch.PairProxy
