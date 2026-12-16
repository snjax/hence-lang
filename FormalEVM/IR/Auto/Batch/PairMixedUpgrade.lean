import FormalEVM.IR.Auto.Batch.PairMixedTotal
import FormalEVM.IR.Auto.Batch.PairUpgradeScope
import FormalEVM.IR.Auto.Batch.PairMigration

/-! A transaction-boundary replacement in a series of client and local
provider calls. Only frames owned by the client use the client's key domain.
Both segments expose their exact execution states and per-call dialogues. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed PairHistory
set_option maxHeartbeats 1200000

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat}
    {caller : World.Address} {j : State} {calls : List Invocation}
    {roles : List (List Header)} {codes : List Bytes} {targets : σ → List Nat}
    {a : σ} {live : LP.Scope} {P : Remote.EffectLaw}

def MixedSegment (code : Bytes) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (safe : σ → Prop) (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (targets : σ → List Nat) (P : Remote.EffectLaw)
    (live : LP.Scope) (caller : World.Address) (calls : List Invocation) (j : State) (a : σ)
    (final : State) (b : σ) : Prop :=
  let linked := Linked caller j.ledger.code code (Ready live slots pairs safe)
  linked j a ∧ linked final b ∧ DSL.Fixed.History ds a b ∧ targets b = targets a ∧
  ∃ receipts chunks, series calls j = some (receipts,final) ∧
    Interleave P caller (fun t z => linked t z ∧ targets z = targets a)
      (Receipt p events slots pairs ds (groups gs r w)) (PairHistory.Accepted ds slots pairs)
      calls j receipts final chunks

/-- Reusable after migration, since the initial state need not be a constructor result. -/
theorem mixedSegment
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (supplied : Remote.Supplies roles codes) (services : Remote.Services P roles codes)
    (pins : Remote.pins j.ledger.code (targets a) codes = true)
    (native : World.Calls.precompile caller = false) (sep : LP.Separate live)
    (direct : ∀ i ∈ calls, i.frame.codeAt = i.frame.owner)
    (scope : ∀ i ∈ calls, i.frame.owner = caller → Covers ds r w live i.frame)
    (leaves : ∀ i ∈ calls, i.frame.owner ≠ caller →
      World.Calls.precompile i.frame.codeAt = false ∧
      World.Execution.Coverage.localOnly (j.ledger.code i.frame.codeAt) = true)
    (start : Linked caller j.ledger.code code (Ready live slots pairs safe) j a) :
    ∃ final b, MixedSegment code slots pairs safe p events ds gs r w targets P live
      caller calls j a final b := by
  obtain ⟨rs,k,ran⟩ := interleaveTotal cert fixed routes supplied pins native sep direct scope leaves start
  obtain ⟨b,chunks,post,past,path⟩ := interleave cert fixed routes services pins native sep direct
    scope leaves start .nil ran
  exact ⟨k,b,start,post,past,(fixed.stable a).history rfl past,rs,chunks,ran,path⟩

/-- A code change away from all configured roles preserves their pinned images. -/
private theorem pinsAt {ns : List Nat} {f g : Remote.Images}
    (away : caller.val ∉ ns) (same : ∀ x, x ≠ caller → g x = f x)
    (pins : Remote.pins f ns codes = true) : Remote.pins g ns codes = true := by
  induction ns generalizing codes with
  | nil => cases codes <;> exact pins
  | cons n ns ih =>
    cases codes with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp pins
      refine (Bool.and_eq_true _ _).mpr ⟨?_, ih (fun h => away (.tail _ h)) tail⟩
      simp only [Remote.registered,List.all_cons,List.all_nil] at head ⊢
      split at head
      next h =>
        have other : (⟨n,h⟩ : World.Address) ≠ caller := by
          intro eq
          exact away (List.mem_cons.mpr (.inl (congrArg Fin.val eq).symm))
        simpa only [dite_eq_left h,same _ other] using head
      · contradiction

variable {τ : Type} {boot' code' : Bytes} {plan' : Timed.Plan} {ctor' : Constructor τ}
    {slots' : τ → List Nat} {pairs' : τ → Nat → Nat → Nat} {safe' : τ → Prop}
    {p' : Bucket.Plan} {events' : List Event} {ds' : List (Endpoint τ)}
    {gs' : List (Group τ)} {r' w' : List Nat} {targets' : τ → List Nat}
    {prev curr : List String} {extend : σ → τ} {qs : List PairScope.Request}

/-- The shared set covers client frames only. All other roots must use local code
at their own address. The checked services law can be chosen independently of
the client or its upgrade. No new provider origin is required at the boundary. -/
def MixedUpgrade (boot code : Bytes) (plan : Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat)
    (extend : σ → τ) (code' : Bytes)
    (slots' : τ → List Nat) (pairs' : τ → Nat → Nat → Nat) (safe' : τ → Prop)
    (p' : Bucket.Plan) (events' : List Event) (ds' : List (Endpoint τ))
    (gs' : List (Group τ)) (r' w' : List Nat)
    (targets : σ → List Nat) (targets' : τ → List Nat)
    (roles : List (List Header)) (codes : List Bytes) (qs : List PairScope.Request) :=
  let keys := PairScope.shared ds r w ds' r' w' qs
  ∃ live, LP.Separate live ∧ ∀ {P : Remote.EffectLaw}, Remote.Services P roles codes →
  ∀ {req : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op op' : Opening)
      (calls calls' : List Invocation),
    let addr := req.addr
    let start := Creation.activate addr runtime s peers op
    Creation.run (boot ++ data) req = .created runtime s fee →
    World.Calls.precompile addr = false →
    (∀ i ∈ calls ++ calls', i.frame.codeAt = i.frame.owner) →
    (∀ i ∈ calls ++ calls', i.frame.owner ≠ addr →
      World.Calls.precompile i.frame.codeAt = false ∧
      World.Execution.Coverage.localOnly (peers.code i.frame.codeAt) = true) →
    (∀ i ∈ calls, i.frame.owner = addr → PairScope.keys ds r w i.frame ⊆ keys) →
    (∀ i ∈ calls', i.frame.owner = addr → PairScope.keys ds' r' w' i.frame ⊆ keys) →
    (∀ a, invoke ctor req (decode plan.types.length data) = .done a →
      addr.val ∉ targets a ∧ Remote.pins start.ledger.code (targets a) codes = true) →
    ∃ a b c prior final,
      let resumed := replaceImage addr code' prior op'
      invoke ctor req (decode plan.types.length data) = .done a ∧
      MixedSegment code slots pairs safe p events ds gs r w targets P live addr calls start a prior b ∧
      resumed.ledger.state.current = prior.ledger.state.current ∧ resumed.ledger.nonce = prior.ledger.nonce ∧
      slots' (extend b) = slots b ∧ pairs' (extend b) = pairs b ∧ targets' (extend b) = targets a ∧
      Remote.pins resumed.ledger.code (targets' (extend b)) codes = true ∧
      MixedSegment code' slots' pairs' safe' p' events' ds' gs' r' w' targets' P live
        addr calls' resumed (extend b) final c

theorem mixedUpgrade
    (migration : Migration prev curr slots slots' pairs pairs' safe safe' extend)
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (next : PairCertificate boot' code' plan' ctor' slots' pairs' safe' p' events' ds' gs' r' w')
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (fixed' : FixedPeers targets' ds') (routes' : Routes roles targets' ds')
    (preserved : ∀ a, targets' (extend a) = targets a)
    (supplied : Remote.Supplies roles codes) (scope : PairScope.Both ds r w ds' r' w' qs) :
    MixedUpgrade boot code plan ctor slots pairs safe p events ds gs r w
      extend code' slots' pairs' safe' p' events' ds' gs' r' w' targets targets' roles codes qs := by
  obtain ⟨live,sep,left,right⟩ := scope
  refine ⟨live,sep,?_⟩
  intro P services req data runtime s fee peers op op' calls calls' addr start made native
    direct leaves covered covered' installed
  obtain ⟨_,_,eq,a,initial,fields,valid,good,zero⟩ := cert.installed.deployed made
  subst runtime
  obtain ⟨image,current⟩ := Creation.activated (addr := addr) (code := code)
    (s := s) (peers := peers) (opening := op)
  have ready : Ready live slots pairs safe a s :=
    ⟨PairState.Represents.initial fields zero (cert.disjoint a),valid,good,
      by rw [zero]; exact fun _ _ => (by decide : 0 < modulus)⟩
  have linked : Linked addr start.ledger.code code (Ready live slots pairs safe) start a :=
    ⟨⟨image,ready.same current⟩,rfl,rfl⟩
  have localAt : ∀ i ∈ calls ++ calls', i.frame.owner ≠ addr →
      World.Calls.precompile i.frame.codeAt = false ∧
      World.Execution.Coverage.localOnly (start.ledger.code i.frame.codeAt) = true := by
    intro i mem other
    change _ ∧ World.Execution.Coverage.localOnly
      (if i.frame.codeAt = addr then code else peers.code i.frame.codeAt) = true
    rw [ite_eq_right (fun eq => other ((direct i mem).symm.trans eq))]
    exact leaves i mem other
  obtain ⟨away,pins⟩ := installed a initial
  obtain ⟨prior,b,before⟩ := mixedSegment cert fixed routes supplied services pins native sep
    (fun i h => direct i (List.mem_append_left _ h))
    (fun i h eq => left _ (covered i h eq))
    (fun i h => localAt i (List.mem_append_left _ h)) linked
  let resumed := replaceImage addr code' prior op'
  have same : ∀ x, x ≠ addr → resumed.ledger.code x = start.ledger.code x := by
    intro x other
    change (if x = addr then code' else prior.ledger.code x) = _
    rw [ite_eq_right other,before.2.1.2.1]
  have kept := (preserved b).trans before.2.2.2.1
  have pins' : Remote.pins resumed.ledger.code (targets' (extend b)) codes = true := by
    rw [kept]
    exact pinsAt away same pins
  have resumedAt : Linked addr resumed.ledger.code code' (Ready live slots' pairs' safe') resumed (extend b) :=
    ⟨⟨by simp [resumed,replaceImage,Opening.enter],(migration.switch before.2.1.1.2).same rfl⟩,rfl,rfl⟩
  obtain ⟨final,c,after⟩ := mixedSegment next fixed' routes' supplied services pins' native sep
    (fun i h => direct i (List.mem_append_right _ h))
    (fun i h eq => right _ (covered' i h eq))
    (by
      intro i h other
      have mem := List.mem_append_right calls h
      rw [same _ (fun eq => other ((direct i mem).symm.trans eq))]
      exact localAt i mem other) resumedAt
  exact ⟨a,b,c,prior,final,initial,before,rfl,rfl,migration.slots b,migration.pairs b,kept,pins',after⟩

end FormalEVM.IR.Auto.Batch.Asset
