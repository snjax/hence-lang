import FormalEVM.IR.Auto.ProxyJournal
import FormalEVM.IR.Auto.Batch.PairMigration
import FormalEVM.IR.Auto.Batch.PairScope

/-! Local Fixed pair tables behind a bytecode proxy. The ABI and storage
    domains include the proxy selector and its reserved word. No injectivity
    assumption is made about pair hashes outside the selected domain. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World.Execution DSL.Fixed FrameProof Coverage PairReceipts PairHistory
open Proof.Account.Proxy ServiceReplay ProxyJournal

set_option maxHeartbeats 400000
set_option maxRecDepth 3500
attribute [local irreducible] World.Execution.run eval World.Execution.drive

variable {σ α β : Type} {live : LP.Scope} {d : Config} {j : State} {f : World.Frame}
  {o : Outcome} {a : σ} {s t : Storage.State}

def Reserved (live : LP.Scope) (slot : Nat) : Prop :=
  ∀ x y, live x y → LP.limit x y ≠ slot

def protects (entries : List PairScope.Key) (slot : Nat) : Bool :=
  entries.all fun k => LP.limit k.1 k.2 != slot

theorem protects.sound {entries : List PairScope.Key} {slot : Nat}
    (ok : protects entries slot = true) : Reserved (PairScope.scope entries) slot :=
  fun x y mem => bne_iff_ne.mp (List.all_eq_true.mp ok (x,y) mem)

/-- Preserves every unused word, even for a revert, a delegated spend
    or an ordinary write whose effect includes a prefix overlay. -/
theorem untouched {slot : Nat} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
    {events : List Event} {ds : List (Endpoint σ)}
    (size : ∀ b, (slots b).length ≤ slot) (disjoint : Reserved live slot)
    (effect : Effects events slots pairs ds live j a f o) :
    (project o.pending f.owner).current slot = (project j f.owner).current slot := by
  rcases effect with ⟨_,back⟩ | ⟨ep,_,_,_,_,⟨_,ordinary⟩ | ⟨active,write⟩⟩
  · rw [back]
  · cases ordinary with
    | abort _ back => rw [back]
    | commit _ res _ _ applied _ =>
      unfold Applied at applied
      rw [applied,overlay,List.getElem?_eq_none (size res.state)]
      rfl
  · cases write with
    | abort _ back => rw [back]
    | commit valid res _ _ _ _ change _ =>
      rw [change.2,overlay,List.getElem?_eq_none (size res.state)]
      exact ite_eq_right (disjoint _ _ (active valid)).symm

/-- Check selectors against the actual four-byte prefix the proxy reads,
    independently of the implementation's dispatcher. -/
def clearABI (ds : List (Endpoint σ)) : Bool :=
  ds.all fun ep => FixedEntry.tag ep.header != Proof.Account.Proxy.selector

theorem clearABI.sound {ds : List (Endpoint σ)} (ok : clearABI ds = true)
    (admin : EVM.read 4 f.data = Proof.Account.Proxy.selector) : ∀ ep ∈ ds, ¬ Hit f ep :=
  fun ep mem hit => bne_iff_ne.mp (List.all_eq_true.mp ok ep mem) (hit.symm.trans admin)

structure Model (σ : Type) where
  code : Bytes
  slots : σ → List Nat
  pairs : σ → Nat → Nat → Nat
  safe : σ → Prop
  router : Bucket.Plan
  events : List Event
  ds : List (Endpoint σ)
  gs : List (Group σ)
  r : List Nat
  w : List Nat
  guarded : Bool

namespace Model
variable {m : Model σ}

def Verified (m : Model σ) : Prop :=
  ∃ boot plan ctor, PairCertificate boot m.code plan ctor m.slots m.pairs m.safe m.router
    m.events m.ds m.gs m.r m.w m.guarded

section
variable {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {guarded : Bool}

/-- Infer the checked inputs from a generated package, including its guard
    mode. The proof argument is erased at replay time. -/
def ofCertificate (_cert : PairCertificate boot code plan ctor slots pairs safe router
    events ds gs r w guarded) : Model σ :=
  ⟨code,slots,pairs,safe,router,events,ds,gs,r,w,guarded⟩

theorem verified (cert : PairCertificate boot code plan ctor slots pairs safe router
    events ds gs r w guarded) : (ofCertificate cert).Verified :=
  ⟨boot,plan,ctor,cert⟩

end

def compatible (m : Model σ) : Bool := localRows m.gs && clearABI m.ds

def tracks (m : Model σ) (live : LP.Scope) (a : σ) (s : Storage.State) :=
  Ready live m.slots m.pairs m.safe a s

theorem tracks.admin (checked : Verified m) (sep : Reserved live tag)
    (pre : tracks m live a s) (e : Storage.Env) :
    tracks m live a (s.store e tag 1) := by
  obtain ⟨_,_,_,cert⟩ := checked
  refine ⟨⟨?_,fun x y xy => (Storage.State.store_other _ _ (sep _ _ xy)).trans
    (pre.1.2 _ _ xy)⟩, pre.2.1.store e tag (by decide), pre.2.2⟩
  unfold Fits
  funext i
  by_cases eq : i = tag
  · have size : (m.slots a).length ≤ tag := Nat.le_trans (cert.disjoint a) (by decide)
    rw [eq,overlay,List.getElem?_eq_none size]
    rfl
  simp only [overlay,Storage.State.store_other _ _ eq]
  exact congrFun pre.1.1 i

def Step (m : Model σ) (j : State) (f : World.Frame) (o : Outcome) (a b : σ) :=
  ReceiptAt m.guarded m.router m.events m.slots m.pairs m.ds (groups m.gs m.r m.w) j a f o b

/-- The bytecode address may differ from the storage owner only for a
    local implementation. Foreign-call groups need a gate at the owner. -/
theorem delegated {entries : List PairScope.Key} (checked : Verified m) (ok : compatible m = true)
    (sep : LP.Separate live) (reserved : Reserved live tag)
    (image : j.ledger.code f.codeAt = m.code) (native : World.Calls.precompile f.codeAt = false)
    (free : ¬ Gate.locked j f.owner) (pre : tracks m live a (project j f.owner))
    (scope : PairScope.keys m.ds m.r m.w f ⊆ entries)
    (domain : live = PairScope.scope entries)
    (actual : World.Execution.run j f = some o) :
    ∃ b, Step m j f o a b ∧ tracks m live b (project o.pending f.owner) ∧
      (project o.pending f.owner).current tag = (project j f.owner).current tag := by
  obtain ⟨_,_,_,cert⟩ := checked
  have rows := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨classified,effects⟩ := dispatchIn (j := j) (f := f) cert (fun _ => rows)
    (fun _ => free) image native (.inr rows) pre (domain.symm ▸ PairScope.includes scope)
  have effect := effects o actual
  obtain ⟨b,change,post⟩ := PairHistory.close cert sep pre effect
  exact ⟨b,⟨actual,classified,change⟩,post,
    untouched (fun x => Nat.le_trans (cert.disjoint x) (by decide)) reserved effect⟩

def keys (m : Model σ) (d : Config) (qs : List RecordedCall) :=
  qs.flatMap fun q => PairScope.keys m.ds m.r m.w (child d q.entry q.frame)

end Model

variable {left : Model α} {right : Model β} {extend : α → β} {addr : World.Address}
  {qs : List RecordedCall} {q : RecordedCall} {xs : List ServiceReplay.Request} {k : State}
  {previous current : List String}

def joint (d : Config) (left : Model α) (right : Model β) (qs : List RecordedCall) :=
  left.keys d qs ++ right.keys d qs

/-- Reserve the upgrade word and reject aliasing keys over the union of
    requests understood by either image, including reverted calls. -/
def accepts (d : Config) (left : Model α) (right : Model β) (qs : List RecordedCall) : Bool :=
  left.compatible && right.compatible && protects (joint d left right qs) tag &&
  PairScope.check (fun k => LP.limit k.1 k.2) (joint d left right qs)

def simulate (left : Model α) (right : Model β) (d : Config) (addr : World.Address)
    (j : State) (xs : List ServiceReplay.Request) : Option (List RecordedCall × State) := do
  let (qs,k) ← replay d addr left.code right.code j xs
  if accepts d left right qs then return (qs,k) else none

/-- A repeated upgrade is an idempotent write. The source migration
    happens on the first committed upgrade only. -/
def promote (extend : α → β) : Sum α β → Sum α β
  | .inl a => .inr (extend a)
  | .inr b => .inr b

def Tracks (left : Model α) (right : Model β) (live : LP.Scope) :
    Sum α β → Storage.State → Prop
  | .inl a, s => s.current tag = 0 ∧ left.tracks live a s
  | .inr b, s => s.current tag = 1 ∧ right.tracks live b s

theorem Tracks.same {z : Sum α β} (ready : Tracks left right live z s)
    (same : t.current = s.current) : Tracks left right live z t := by
  cases z <;> exact ⟨(congrFun same tag).trans ready.1,Ready.same ready.2 same⟩

def Forward (m : Model σ) (d : Config) (q : RecordedCall) (a b : σ) :=
  let j := q.entry
  let f := q.frame
  ∃ o, route d j f = some (.delegated o) ∧ q.receipt = relay d j f o ∧
    m.Step (ticket d j f).entry (child d j f) o a b

inductive Change (left : Model α) (right : Model β) (extend : α → β)
    (d : Config) (q : RecordedCall) : Sum α β → Sum α β → Prop
  | failed {z} : q.receipt.exit.success = false → Change left right extend d q z z
  | admin {z} : MayUpgrade d q.frame → adminNeed q.entry q.frame ≤ q.frame.gas →
      Change left right extend d q z (promote extend z)
  | earlier {a b} : Forward left d q a b → Change left right extend d q (.inl a) (.inl b)
  | later {a b} : Forward right d q a b → Change left right extend d q (.inr a) (.inr b)

inductive Audit (left : Model α) (right : Model β) (extend : α → β)
    (d : Config) (live : LP.Scope) : Sum α β → List RecordedCall → Sum α β → Prop
  | nil {z} : Audit left right extend d live z [] z
  | cons {z u last q qs} : Tracks left right live z q.before →
      Change left right extend d q z u → Tracks left right live u q.atExit →
      Audit left right extend d live (if q.keep then u else z) qs last →
      Audit left right extend d live z (q::qs) last

theorem authorized (installed : Installed d.runtime q.entry q.frame)
    (ran : World.Execution.run q.entry q.frame = some q.receipt)
    (hit : EVM.read 4 q.frame.data = Proof.Account.Proxy.selector) :
    q.receipt.exit.success = true ↔ MayUpgrade d q.frame ∧
      adminNeed q.entry q.frame ≤ q.frame.gas := by
  rw [Option.some.inj (ran.symm.trans (adminRun installed.native installed.image hit))]
  exact activate_iff d _ _ hit

theorem target {v : Bool} (bit : (project j f.owner).current tag = v.toNat) :
    (child d j f).codeAt = if v then d.second else d.first := by
  change Fin.ofNat (2^160) (d.word ((project j f.owner).current tag)) = _
  rw [bit,d.link]

theorem starts (d : Config) (j : State) (f : World.Frame) :
    (project (ticket d j f).entry f.owner).current = (project j f.owner).current := by
  change (if f.owner = f.owner then (localState j f).current else _) = _
  exact ite_eq_left rfl

private theorem acceptedOnly (ok : (relay d j f o).exit.success = true) :
    (relay d j f o).pending.ledger.state.current = o.pending.ledger.state.current := by
  unfold relay at ok ⊢
  dsimp only at ok ⊢
  split
  next success =>
    rw [ite_eq_left success] at ok
    unfold accepted at ok ⊢
    split at ok
    · contradiction
    rename_i paid
    rw [ite_eq_right paid]
    change (if o.exit.success then o.pending else (paused d j f).journal).ledger.state.current = _
    rw [ite_eq_left success]
  next failure =>
    rw [ite_eq_right failure] at ok
    unfold Proof.Account.Proxy.denied at ok
    split at ok <;> contradiction

theorem activated (ok : (adminReceipt d j f).exit.success = true) :
    (project (adminReceipt d j f).pending f.owner).current =
      ((project j f.owner).store (context j f) tag 1).current := by
  unfold adminReceipt at ok ⊢
  split at ok
  next yes =>
    rw [ite_eq_left yes]
    split at ok
    · contradiction
    rename_i paid
    rw [ite_eq_right paid]
    exact congrArg Storage.State.current (project_patch _ _ _)
  next => split at ok <;> contradiction

theorem adminOnly (routed : route d j f = some .admin) :
    EVM.read 4 f.data = Proof.Account.Proxy.selector := by
  unfold route at routed
  split at routed
  · assumption
  split at routed
  · cases routed
  split at routed
  · cases routed
  cases body : World.Execution.run (ticket d j f).entry (child d j f) with
  | none => rw [body] at routed; cases routed
  | some out =>
    rw [body] at routed
    change (if (World.Calls.data out.exit).length ≤ d.width then some (Route.delegated out)
        else none) = some .admin at routed
    split at routed <;> cases routed

-- Isolate owner projection before expanding the gas calculation and the
-- address derived from the tag. Direct reduction on the full record is costly.
private theorem copied (f : World.Frame) (g : Nat) (x : World.Address) :
    ({f with codeAt := x, gas := g} : World.Frame).owner = f.owner := rfl

theorem child_owner (d : Config) (j : State) (f : World.Frame) :
    (child d j f).owner = f.owner :=
  copied f (grant d j f) (message d j f).target

/-- The selected code uses the proxy's storage and transient guard. -/
theorem childEntry {m : Model σ} {v : Bool}
    (stored : (project j f.owner).current tag = v.toNat) (pre : m.tracks live a (project j f.owner))
    (image : j.ledger.code (if v then d.second else d.first) = m.code)
    (native : World.Calls.precompile (if v then d.second else d.first) = false)
    (free : ¬ Gate.locked j f.owner) :
    (ticket d j f).entry.ledger.code (child d j f).codeAt = m.code ∧
    World.Calls.precompile (child d j f).codeAt = false ∧
    ¬Gate.locked (ticket d j f).entry (child d j f).owner ∧
    m.tracks live a (project (ticket d j f).entry (child d j f).owner) := by
  have dest := target (v := v) (d := d) (j := j) (f := f) stored
  refine ⟨by rw [dest]; exact image, by rw [dest]; exact native, ?_, ?_⟩
  · have flag : (ticket d j f).entry.ledger.state.transient = j.ledger.state.transient := rfl
    unfold Gate.locked
    rw [flag,child_owner]
    exact free
  · rw [child_owner]
    exact Ready.same pre (starts d j f)

/-- Both local-only and gated hosts commit the child's projection exactly
    when the entire relay, including the return-data copy, succeeds. -/
theorem forwardedOf {m : Model σ} {v : Bool}
    (stored : q.before.current tag = v.toNat)
    (routed : route d q.entry q.frame = some (.delegated o))
    (result : q.receipt = relay d q.entry q.frame o)
    (success : q.receipt.exit.success = true)
    (effect : ∃ b, m.Step (ticket d q.entry q.frame).entry (child d q.entry q.frame) o a b ∧
      m.tracks live b (project o.pending (child d q.entry q.frame).owner) ∧
      (project o.pending (child d q.entry q.frame).owner).current tag =
        (project (ticket d q.entry q.frame).entry (child d q.entry q.frame).owner).current tag) :
    ∃ b, Forward m d q a b ∧ q.atExit.current tag = v.toNat ∧ m.tracks live b q.atExit := by
  have slots := starts d q.entry q.frame
  obtain ⟨b,step,post,bit⟩ := effect
  rw [child_owner] at post bit
  have saved : q.atExit.current = (project o.pending q.frame.owner).current := by
    rw [result] at success
    rw [RecordedCall.atExit,result]
    exact congrFun (acceptedOnly success) q.frame.owner
  exact ⟨b,⟨o,routed,result,step⟩,(congrFun saved tag).trans
    (bit.trans ((congrFun slots tag).trans stored)),Ready.same post saved⟩

private theorem forwarded {m : Model σ} {v : Bool} {entries : List PairScope.Key}
    (cert : m.Verified) (ok : m.compatible = true)
    (sep : LP.Separate live) (reserved : Reserved live tag)
    (stored : q.before.current tag = v.toNat) (pre : m.tracks live a q.before)
    (image : q.entry.ledger.code (if v then d.second else d.first) = m.code)
    (native : World.Calls.precompile (if v then d.second else d.first) = false)
    (free : ¬ Gate.locked q.entry q.frame.owner)
    (scope : PairScope.keys m.ds m.r m.w (child d q.entry q.frame) ⊆ entries)
    (domain : live = PairScope.scope entries)
    (routed : route d q.entry q.frame = some (.delegated o))
    (result : q.receipt = relay d q.entry q.frame o)
    (success : q.receipt.exit.success = true) :
    ∃ b, Forward m d q a b ∧ q.atExit.current tag = v.toNat ∧ m.tracks live b q.atExit := by
  obtain ⟨img,nat,unlocked,start⟩ := childEntry (v := v) (d := d) (j := q.entry)
    (f := q.frame) stored pre image native free
  apply forwardedOf (v := v) stored routed result success
  exact Model.delegated (entries := entries) (f := child d q.entry q.frame)
    (a := a) (o := o) (j := (ticket d q.entry q.frame).entry) cert ok sep reserved img nat unlocked start scope domain (ProxyJournal.entered routed).2.1

variable {entries : List PairScope.Key} {z : Sum α β}

/-- All variable checks have finite witnesses. Constructor agreement for
    the proxy's starting storage is still supplied by its deployer. -/
structure Checked (left : Model α) (right : Model β) (extend : α → β)
    (entries : List PairScope.Key) : Prop where
  earlier : left.Verified
  later : right.Verified
  compatible : left.compatible = true ∧ right.compatible = true
  sep : LP.Separate (PairScope.scope entries)
  reserved : Reserved (PairScope.scope entries) tag
  migration : ∃ previous current, Migration previous current left.slots right.slots
    left.pairs right.pairs left.safe right.safe extend

theorem Checked.next (h : Checked left right extend entries)
    (installed : Installed d.runtime q.entry q.frame)
    (admitted : Admitted d left.code right.code q.entry q.frame)
    (ran : World.Execution.run q.entry q.frame = some q.receipt)
    (scope : PairScope.keys left.ds left.r left.w (child d q.entry q.frame) ⊆ entries ∧
             PairScope.keys right.ds right.r right.w (child d q.entry q.frame) ⊆ entries)
    (pre : Tracks left right (PairScope.scope entries) z q.before) :
    ∃ u, Change left right extend d q z u ∧ Tracks left right (PairScope.scope entries) u q.atExit := by
  cases success : q.receipt.exit.success with
  | false =>
    exact ⟨z,.failed success,by rw [RecordedCall.atExit,(Rollback.ofRun ran success).pending]; exact pre⟩
  | true =>
    obtain ⟨one,two,nat1,nat2,_,_,_,free,r,routed,_⟩ := admitted
    have out := Option.some.inj (ran.symm.trans (runs installed.image installed.native routed))
    cases r with
    | short => rw [out] at success; contradiction
    | deep =>
      rw [out] at success
      simp only [Route.result,Proof.Account.Proxy.denied] at success
      split at success <;> contradiction
    | admin =>
      have hit := adminOnly routed
      obtain ⟨auth,gas⟩ := (authorized installed ran hit).mp success
      refine ⟨_,.admin auth gas,?_⟩
      change q.receipt = adminReceipt d q.entry q.frame at out
      rw [out] at success
      rw [RecordedCall.atExit,out]
      apply Tracks.same _ (activated success)
      cases z with
      | inl a =>
        obtain ⟨_,_,migration⟩ := h.migration
        exact ⟨by simp [Storage.State.store],migration.switch
          (Model.tracks.admin h.earlier h.reserved pre.2 _)⟩
      | inr b => exact ⟨by simp [Storage.State.store],Model.tracks.admin h.later h.reserved pre.2 _⟩
    | delegated o =>
      cases z with
      | inl a =>
        obtain ⟨b,step,post⟩ := forwarded (v := false) (d := d) (q := q) h.earlier h.compatible.1
          h.sep h.reserved pre.1 pre.2 one nat1 free scope.1 rfl routed out success
        exact ⟨_,.earlier step,post⟩
      | inr a =>
        obtain ⟨b,step,post⟩ := forwarded (v := true) (d := d) (q := q) h.later h.compatible.2
          h.sep h.reserved pre.1 pre.2 two nat2 free scope.2 rfl routed out success
        exact ⟨_,.later step,post⟩

theorem settledOf (back : q.receipt.exit.success = false → q.receipt.pending = q.entry)
    (keep : q.keep = true) : q.after = q.atExit := by
  rw [RecordedCall.after,ite_eq_left keep,RecordedCall.atExit]
  unfold World.Attempt.finish
  cases exit : q.receipt.exit.success with
  | true => rfl
  | false => rw [back exit]; rfl

theorem settled (ran : World.Execution.run q.entry q.frame = some q.receipt)
    (keep : q.keep = true) : q.after = q.atExit :=
  settledOf (fun failed => (Rollback.ofRun ran failed).pending) keep

private theorem subset_union {x y z : List PairScope.Key} :
    x ++ y ⊆ z ↔ x ⊆ z ∧ y ⊆ z := by
  simp

theorem Checked.audit (h : Checked left right extend entries)
    (record : Recorded d.runtime addr (Admitted d left.code right.code) s qs t)
    (included : joint d left right qs ⊆ entries)
    (pre : Tracks left right (PairScope.scope entries) z s) :
    ∃ last, Audit left right extend d (PairScope.scope entries) z qs last ∧
      Tracks left right (PairScope.scope entries) last t := by
  induction record generalizing z with
  | nil => exact ⟨_,.nil,pre⟩
  | @cons st q rest final _ installed admitted same ran _ ih =>
    simp only [joint,Model.keys,List.flatMap_cons,subset_union] at included
    have ready := pre.same same
    obtain ⟨u,step,post⟩ := h.next installed admitted ran ⟨included.1.1,included.2.1⟩ ready
    have after : Tracks left right (PairScope.scope entries) (if q.keep then u else z) q.after := by
      split
      next keep => rwa [settled ran keep]
      next drop => rwa [RecordedCall.after,ite_eq_right drop]
    obtain ⟨last,tail,endReady⟩ := ih (subset_union.mpr ⟨included.1.2,included.2.2⟩) after
    exact ⟨last,.cons ready step post tail,endReady⟩

/-- No abstract image swap is assumed. The request sequence executes the
    actual proxy. A successful administrative request performs the checked
    migration, and a discarded attempt restores the previous model. -/
theorem certify {a : α} (earlier : left.Verified) (later : right.Verified)
    (migration : Migration previous current left.slots right.slots left.pairs right.pairs
      left.safe right.safe extend)
    (played : simulate left right d addr j xs = some (qs,k))
    (initial : left.tracks (PairScope.scope (joint d left right qs)) a (project j addr)) :
    let active := PairScope.scope (joint d left right qs)
    driveJournal j xs = some (qs,k) ∧ Checked left right extend (joint d left right qs) ∧
    (∃ t, Recorded d.runtime addr (Admitted d left.code right.code) (project j addr) qs t ∧
      k.ledger.state.current addr = t.current) ∧
    ∃ last, Audit left right extend d active (.inl a) qs last ∧
      Tracks left right active last (project k addr) := by
  unfold simulate at played
  cases executed : replay d addr left.code right.code j xs with
  | none => rw [executed] at played; cases played
  | some pair =>
    rcases pair with ⟨calls,post⟩
    rw [executed] at played
    simp only [bind,Option.bind,pure,Pure.pure] at played
    split at played
    · rename_i ok
      cases played
      simp only [accepts,Bool.and_eq_true] at ok
      have h : Checked left right extend (joint d left right qs) :=
        ⟨earlier,later,ok.1.1,PairScope.separate ok.2,protects.sound ok.1.2,_,_,migration⟩
      obtain ⟨_,zero,ran,t,record,final⟩ := ProxyJournal.sound executed
      obtain ⟨z,path,endReady⟩ := h.audit (z := .inl a) record (fun _ mem => mem) ⟨zero,initial⟩
      exact ⟨ran,h,⟨t,record,final⟩,z,path,endReady.same final⟩
    · contradiction

end FormalEVM.IR.Auto.Batch.PairProxy
