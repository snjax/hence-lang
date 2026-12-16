import FormalEVM.IR.Auto.Batch.PairStock
import FormalEVM.IR.Auto.Rollback

/-! A series can alternate a paired client and direct calls to local providers.
Only the client's child calls form the transcript. Direct provider calls use
the same physical ledger, including approvals made between two client calls. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls PairHistory
set_option maxHeartbeats 1200000

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat} {P : Remote.EffectLaw}
    {caller : World.Address} {images : Remote.Images} {j final : State}
    {calls : List Invocation} {receipts : List Outcome} {chunks : List (List Calls.Visit)}
    {codes : List Bytes} {targets : σ → List Nat} {a : σ} {live : LP.Scope}

/-- The address, not a selector, distinguishes a pool step from a token
step. Keep a singleton dialogue to reuse the verified pool settlement rule. -/
inductive Interleave (P : Remote.EffectLaw) (caller : World.Address)
    (linked : State → σ → Prop) (step : State → σ → World.Frame → Outcome → σ → Prop)
    (accept : σ → State → World.Frame → Outcome → List Calls.Visit → Prop) :
    List Invocation → State → List Outcome → State → List (List Calls.Visit) → Prop
  | nil {j : State} : Interleave P caller linked step accept [] j [] j []
  | client {i : Invocation} {j : State} {o vs} {a : σ} {b rest rs k tail}
      (path : Timeline P caller [i] j [o] o.pending [vs])
      (dialogue : Dialogues linked step accept [i] j a [o] o.pending b [vs])
      (more : Interleave P caller linked step accept rest o.pending rs k tail) :
      Interleave P caller linked step accept (i :: rest) j (o :: rs) k (vs :: tail)
  | token {i : Invocation} {j : State} {o rest rs k tail}
      (other : i.frame.owner ≠ caller) (direct : i.frame.codeAt = i.frame.owner)
      (native : World.Calls.precompile i.frame.codeAt = false)
      (ran : World.Execution.run (i.enter j) i.frame = some o)
      (quiet : o.observed = [])
      (more : Interleave P caller linked step accept rest o.pending rs k tail) :
      Interleave P caller linked step accept (i :: rest) j (o :: rs) k ([] :: tail)

private theorem entered (i : Invocation) (installed : j.ledger.code = images) :
    (i.enter j).ledger.code = images := by
  unfold Invocation.enter
  split <;> exact installed

/-- Extract the client's verified dialogues directly from a completed
execution. The non-client frames may have any calldata, but must run
locally without callbacks. No provider's reply is assumed truthful. -/
theorem interleave {roles : List (List Header)} {initial : σ}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (services : Remote.Services P roles codes) (pins : Remote.pins images (targets initial) codes = true)
    (native : World.Calls.precompile caller = false) (sep : LP.Separate live)
    (direct : ∀ i ∈ calls, i.frame.codeAt = i.frame.owner)
    (scope : ∀ i ∈ calls, i.frame.owner = caller → Covers ds r w live i.frame)
    (leaves : ∀ i ∈ calls, i.frame.owner ≠ caller →
      World.Calls.precompile i.frame.codeAt = false ∧
      World.Execution.Coverage.localOnly (images i.frame.codeAt) = true)
    (start : Linked caller images code (Ready live slots pairs safe) j a)
    (past : DSL.Fixed.History ds initial a)
    (actual : series calls j = some (receipts,final)) :
    ∃ b chunks, Linked caller images code (Ready live slots pairs safe) final b ∧
      DSL.Fixed.History ds initial b ∧
      Interleave P caller
        (fun t z => Linked caller images code (Ready live slots pairs safe) t z ∧ targets z = targets initial)
        (Receipt p events slots pairs ds (groups gs r w)) (PairHistory.Accepted ds slots pairs)
        calls j receipts final chunks := by
  induction calls generalizing j a receipts with
  | nil =>
    cases Option.some.inj actual
    exact ⟨a,[],start,past,.nil⟩
  | cons i rest ih =>
    rw [series] at actual
    obtain ⟨o,ran,tail⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨⟨rs,k⟩,next,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj eq
    have go := fun {z : σ} => ih (a := z) (fun v h => direct v (.tail _ h)) (fun v h => scope v (.tail _ h))
      (fun v h => leaves v (.tail _ h)) (receipts := rs) (j := o.pending)
    have entry : Linked caller images code (Ready live slots pairs safe) (i.enter j) a := by
      unfold Invocation.enter
      split
      · exact start
      · exact ⟨⟨start.1.1,start.1.2.same rfl⟩,start.2.1,rfl⟩
    have stable := Remote.keepImages entry.2.1 ran
    have installed : o.pending.ledger.code caller = code := by
      rw [stable,← start.2.1]; exact start.1.1
    have same := direct i List.mem_cons_self
    by_cases owner : i.frame.owner = caller
    · have image := same.trans owner
      have ⟨classified,effect⟩ := PairHistory.dispatch (j := i.enter j) (f := i.frame)
        cert (by simp) (by simp) (image.symm ▸ entry.1.1) (image.symm ▸ native) same
        (owner.symm ▸ entry.1.2) (scope i List.mem_cons_self owner)
      obtain ⟨b,change,ready⟩ := PairHistory.close cert sep (owner.symm ▸ entry.1.2) (effect o ran)
      have receipt : Receipt p events slots pairs ds (groups gs r w) (i.enter j) a i.frame o b :=
        ⟨ran,classified,change⟩
      have now := change.advance past
      have fixedA := (fixed.stable initial).history rfl past
      obtain ⟨vs,observed,accept⟩ := PairHistory.scan cert routes services receipt
        (by rw [entry.2.1,fixedA]; exact pins)
      rw [owner] at observed
      have post : Linked caller images code (Ready live slots pairs safe) o.pending b := by
        refine ⟨⟨installed,owner ▸ ready⟩,stable,?_⟩
        cases change with
        | abort _ back => rw [back]; exact entry.2.2
        | commit _ _ _ _ _ _ _ _ _ release => rwa [owner] at release
      obtain ⟨z,chunks,last,history,more⟩ := go post now next
      exact ⟨z,_,last,history,.client
        (.cons ⟨image,owner⟩ ran observed (fun h => (Rollback.ofRun ran h).pending) .nil)
        (.cons ⟨start,fixedA⟩ ⟨entry,fixedA⟩ receipt accept
          (.nil ⟨post,(fixed.stable initial).history rfl now⟩)) more⟩
    obtain ⟨foreign,leaf⟩ := leaves i List.mem_cons_self owner
    have quiet := World.Execution.Coverage.local_quiet leaf (congrFun entry.2.1 _) ran
    have off := Remote.Between.unobserved ran quiet
    have post : Linked caller images code (Ready live slots pairs safe) o.pending a :=
      ⟨⟨installed,entry.1.2.same (off.storage _ (Ne.symm owner))⟩,stable,
        off.free _ (Ne.symm owner) entry.2.2⟩
    obtain ⟨z,chunks,last,history,more⟩ := go post past next
    exact ⟨z,_,last,history,.token owner same foreign ran quiet more⟩

variable {linked : State → σ → Prop} {step : State → σ → World.Frame → Outcome → σ → Prop}
    {d : Endpoint σ} {header : Header} {flow : Rule σ}

theorem Interleave.every {sources : List Source} {claim : State → World.Frame → Outcome → Prop}
    (path : Interleave P caller linked step (PairHistory.Accepted ds slots pairs)
      calls j receipts final chunks)
    (proof : PairHistory.Flow ds slots pairs d header flow)
    (connected : ∀ ⦃t z⦄, linked t z → targets z = targets a ∧ Fits slots z (project t caller))
    (books : Books sources caller images j receipts chunks)
    (pins : Remote.pins images (targets a) codes = true)
    (derive : ∀ ⦃s z f tr j o⦄, targets s = targets a → Fits slots s (project j f.owner) →
      Fits slots z (project o.pending f.owner) → flow s f tr z →
      Payments sources (targets a) codes j o.pending f tr → claim j f o) :
    Every d (fun j f o => f.owner = caller → claim j f o) j calls receipts := by
  induction path with
  | nil => exact .nil
  | token other _ _ _ _ _ ih =>
    refine .cons (fun _ _ h => False.elim (other h)) (ih ?_)
    intro src mem
    cases books src mem with | cons _ _ tail => exact tail
  | @client i j o vs _ _ _ _ _ _ port dialogue _ ih =>
    cases port with
    | cons direct _ _ _ _ =>
      have head : Books sources caller images j [o] [vs] := by
        intro src mem
        cases books src mem with | cons paid fail _ => exact .cons paid fail .nil
      have check := Asset.every proof dialogue connected head (by simpa) pins derive
      cases check with
      | cons checked _ =>
        refine .cons (fun hit ok _ => checked hit ok) (ih ?_)
        intro src mem
        cases books src mem with | cons _ _ tail => exact tail

/-- A successful direct token call has a source history step and actual
balances on both sides. Additional methods (e.g. approve) retain their DSL
postcondition; no transfer law is assumed for an arbitrary selector. -/
def DirectToken (base : Nat) (book : σ → Nat → Nat) (safe : σ → Prop)
    (ds : List (Endpoint σ)) (d : Endpoint σ) (j : State) (f : World.Frame) (o : Outcome) :=
  ∃ a b, safe a ∧ safe b ∧ DSL.Fixed.History ds a b ∧
    Remote.Off f.owner j o.pending ∧
    (∃ i : Invocation, i.frame = f ∧ World.Execution.run (i.enter j) f = some o ∧
      ∃ tr res, (Remote.program d a (i.enter j) f).replay tr = some (.success res) ∧
        res.state = b ∧ o.exit = .returned (payload res.values)) ∧
    (∀ who : World.Address, value base j f.owner who.val = book a who.val ∧
      value base o.pending f.owner who.val = book b who.val) ∧
    let args := Surface.params d.header (World.Pure.input f)
    (∀ k, d.header = TokenPeer.interface .balanceOf → args = [k] →
      o.exit = .returned (payload [book a k]) ∧ book b = book a ∧ book a k < 2^256) ∧
    (∀ dst n, d.header = TokenPeer.interface .transfer → args = [dst,n] →
      o.exit = .returned (payload [1]) ∧ Moves (book a) (book b) f.sender.val dst n) ∧
    (∀ src dst n, d.header = TokenPeer.interface .transferFrom → args = [src,dst,n] →
      o.exit = .returned (payload [1]) ∧ Moves (book a) (book b) src dst n) ∧
    (d.header = TokenPeer.interface .totalSupply → book b = book a)

variable {guarded : Bool} {book : σ → Nat → Nat} {base : Nat}
    {scope : World.Address → LP.Scope} {peers : Peers} {b : World.Address → σ}

private theorem applyDirect {i : Invocation} {o : Outcome}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → localRows gs = true)
    (settles : Settles book ds slots pairs events)
    (layout : Physical book slots base)
    (sep : ∀ x, images x = code → LP.Separate (scope x))
    (entry : AtEntry guarded code slots pairs safe caller images peers scope (i.enter j) b)
    (installed : (i.enter j).ledger.code = images)
    (direct : i.frame.codeAt = i.frame.owner)
    (native : World.Calls.precompile i.frame.codeAt = false)
    (ran : World.Execution.run (i.enter j) i.frame = some o) (quiet : o.observed = [])
    (seen : peers i.frame.owner) (cover : Covers ds r w (scope i.frame.owner) i.frame) :
    ∃ next, AtEntry guarded code slots pairs safe caller images peers scope o.pending next ∧
      ∀ d ∈ ds, Hit i.frame d → o.exit.success = true → images i.frame.owner = code →
        DirectToken base book safe ds d j i.frame o := by
  have off := Remote.Between.unobserved ran quiet
  by_cases hit : images i.frame.owner = code
  · obtain ⟨ne,free,pre⟩ := entry _ seen hit
    obtain ⟨_,effect⟩ := PairHistory.dispatch (j := i.enter j) (f := i.frame) cert policy
      (fun h busy => busy (free h)) (by rw [installed,direct,hit]) native direct pre cover
    obtain ⟨z,change,post⟩ := PairHistory.close cert (sep _ hit) pre (effect o ran)
    refine ⟨fun x => if x = i.frame.owner then z else b x,?_,?_⟩
    · intro x active image
      by_cases same : x = i.frame.owner
      · subst x
        refine ⟨ne,?_,by simpa using post⟩
        cases change with
        | abort _ back => rw [back]; exact free
        | commit _ _ _ _ _ _ _ _ _ release => exact fun _ => release
      obtain ⟨away,unlocked,source⟩ := entry _ active image
      exact ⟨away,fun h => off.free x same (unlocked h),
        by simpa only [same,↓reduceIte] using source.same (t := project o.pending x) (off.storage x same)⟩
    intro d mem selected success _
    refine ⟨_,_,pre.2.2.1,post.2.2.1,change.advance .nil,
      (Remote.Off.opening _ _ i).trans off.storage,⟨i,rfl,ran,?_⟩,?_,
      settles _ _ _ _ _ d mem selected change success⟩
    · cases change with
      | abort failed _ => rw [failed] at success; contradiction
      | @commit e here chosen _ _ tr res replay output _ _ =>
        have eq := uniqueSelector cert.routed here mem (chosen.symm.trans selected)
        subst e
        exact ⟨tr,res,replay,rfl,output⟩
    intro who
    refine ⟨?_,layout _ _ post.1.1 who.val who.isLt⟩
    have read := layout _ _ pre.1.1 who.val who.isLt
    unfold Invocation.enter at read
    split at read <;> exact read
  refine ⟨b,?_,fun _ _ _ _ eq => False.elim (hit eq)⟩
  intro x active image
  have away : x ≠ i.frame.owner := fun h => hit (h ▸ image)
  obtain ⟨ne,free,pre⟩ := entry _ active image
  exact ⟨ne,fun h => off.free x away (free h),pre.same (off.storage _ away)⟩

variable {τ : Type} {link : State → τ → Prop}
    {advance : State → τ → World.Frame → Outcome → τ → Prop}
    {accept : τ → State → World.Frame → Outcome → List Calls.Visit → Prop}

/-- The token book is advanced once per actual frame. The caller and each
provider can have unrelated state types, balance-table bases and methods.
A failed invocation is recorded with its original persistent storage. -/
theorem Interleave.account
    (path : Interleave P caller link advance accept calls j receipts final chunks)
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → localRows gs = true)
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (std : Standard book ds) (layout : Physical book slots base)
    (sep : ∀ x, images x = code → LP.Separate (scope x))
    (installed : j.ledger.code = images)
    (start : AtEntry guarded code slots pairs safe caller images peers scope j b)
    (pool : ∀ vs ∈ chunks, ∀ v ∈ vs,
      peers v.frame.owner ∧ Covers ds r w (scope v.frame.owner) v.frame)
    (direct : ∀ i ∈ calls, i.frame.owner ≠ caller →
      peers i.frame.owner ∧ Covers ds r w (scope i.frame.owner) i.frame) :
    ∃ last, AtEntry guarded code slots pairs safe caller images peers scope final last ∧
      (SupplyReceipt book safe ds slots pairs events → Stock images code base j receipts chunks) ∧
      Archive caller images code base j receipts chunks ∧
      ∀ d ∈ ds, Every d (fun t f o => f.owner ≠ caller → images f.owner = code →
        DirectToken base book safe ds d t f o) j calls receipts := by
  have rules := PairHistory.books (caller := caller) (peers := peers) acts sep
  have law : Settles book ds slots pairs events := std.settles cert.routed
  induction path generalizing b with
  | nil => exact ⟨b,start,fun _ => .nil,.nil,fun _ _ => .nil⟩
  | @client i j o vs _ _ _ _ _ _ port _ _ ih =>
    have covered : ∀ ws ∈ [vs], ∀ v ∈ ws,
        peers v.frame.owner ∧ Covers ds r w (scope v.frame.owner) v.frame := by
      simpa only [List.forall_mem_singleton] using pool vs List.mem_cons_self
    obtain ⟨next,steps,post⟩ := port.replayBy rules start installed covered
    have seen : ∀ x, reached [vs] x → peers x := by
      rintro x ⟨ws,h,v,hv,rfl⟩; exact (covered ws h v hv).1
    have first := archive layout (net acts law) port steps start installed seen
    have held := fun total => inventoryAt acts law total layout port steps start installed seen
    cases port with
    | cons owner ran _ _ _ =>
      obtain ⟨last,ready,stock,tail,effects⟩ := ih (Remote.keepImages (entered i installed) ran)
        post (fun ws h => pool ws (.tail _ h)) (fun k h => direct k (.tail _ h))
      cases first with
      | cons paid failed _ =>
        refine ⟨last,ready,?_,.cons paid failed tail,fun d mem =>
          .cons (fun _ _ ne => False.elim (ne owner.2)) (effects d mem)⟩
        intro total
        cases held total with
        | cons opening _ => exact .cons opening (stock total)
  | @token i j o _ _ _ _ other same native ran quiet _ ih =>
    have entry := rules.reframe start (Remote.Off.opening _ _ i) (by
      intro x _ zero
      unfold Invocation.enter
      split <;> first | exact zero | rfl)
    obtain ⟨active,scope⟩ := direct i List.mem_cons_self other
    obtain ⟨next,post,check⟩ := applyDirect cert policy law layout sep entry
      (entered i installed) same native ran quiet active scope
    obtain ⟨last,ready,stock,tail,effects⟩ := ih (Remote.keepImages (entered i installed) ran)
      post (fun ws h => pool ws (.tail _ h)) (fun k h => direct k (.tail _ h))
    refine ⟨last,ready,fun total => .skip (stock total),.cons (by simp [Used]) ?_ tail,fun d mem =>
      .cons (fun hit ok _ => check d mem hit ok) (effects d mem)⟩
    intro fail
    rw [(Rollback.ofRun ran fail).pending]
    unfold Invocation.enter
    split <;> rfl

/-- Add only direct keys at this address, so another token's approvals
and the client's local LP approvals cannot pollute this token's scope. -/
def directKeys (ds : List (Endpoint σ)) (r w : List Nat) (calls : List Invocation)
    (x : World.Address) : List PairScope.Key :=
  calls.flatMap fun i => if i.frame.owner = x then PairScope.keys ds r w i.frame else []

def involved (caller : World.Address) (calls : List Invocation) (chunks : List (List Calls.Visit)) :
    Peers := fun x => reached chunks x ∨ (x ≠ caller ∧ ∃ i ∈ calls, i.frame.owner = x)

def interleavedProvider (boot code : Bytes) (ds : List (Endpoint σ)) (r w : List Nat)
    (base : Nat) (calls : List Invocation) : Source :=
  ⟨code,base,fun caller j chunks =>
    let keys := fun x => PairScope.scope (visitedKeys ds r w chunks (directKeys ds r w calls) x)
    (∀ x, j.ledger.code x = code → LP.Separate (keys x)) ∧
    (∀ x, involved caller calls chunks x → j.ledger.code x = code →
      Origin boot ds r w caller j x (keys x))⟩

/-- Generate one audit per provider implementation, even when several
addresses run the same image. All child visits count, including calls
rolled back by the parent. The direct-call receipt is never a child. -/
theorem Interleave.audit
    (path : Interleave P caller link advance accept calls j receipts final chunks)
    (empty : σ) (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (noPeers : IR.Auto.Coverage.NoPeers ds gs)
    (policy : guarded = false → localRows gs = true)
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (std : Standard book ds) (layout : Physical book slots base)
    (free : guarded = false → ∀ x, j.ledger.state.transient x 0 = 0)
    (setup : (interleavedProvider boot code ds r w base calls).setup caller j chunks) :
    (SupplyReceipt book safe ds slots pairs events → Stock j.ledger.code code base j receipts chunks) ∧
    Archive caller j.ledger.code code base j receipts chunks ∧
      ∀ d ∈ ds, Every d (fun t f o => f.owner ≠ caller → j.ledger.code f.owner = code →
        DirectToken base book safe ds d t f o) j calls receipts := by
  obtain ⟨sep,origin⟩ := setup
  obtain ⟨_,start,_⟩ := initialBooks empty cert noPeers policy free sep origin
  have checked := path.account cert policy acts std layout sep rfl start
  have covered : ∀ vs ∈ chunks, ∀ v ∈ vs, involved caller calls chunks v.frame.owner ∧
      Covers ds r w (PairScope.scope (visitedKeys ds r w chunks (directKeys ds r w calls) v.frame.owner))
        v.frame := by
    intro vs hv v mem
    refine ⟨.inl ⟨vs,hv,v,mem,rfl⟩,PairScope.includes ?_⟩
    intro key h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨vs,hv,
      List.mem_flatMap.mpr ⟨v,mem,by simpa using h⟩⟩)
  have admitted : ∀ i ∈ calls, i.frame.owner ≠ caller → involved caller calls chunks i.frame.owner ∧
      Covers ds r w (PairScope.scope (visitedKeys ds r w chunks (directKeys ds r w calls) i.frame.owner))
        i.frame := by
    intro i mem ne
    refine ⟨.inr ⟨ne,i,mem,rfl⟩,PairScope.includes ?_⟩
    intro key h
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,mem,by simpa using h⟩)
  obtain ⟨_,_,result⟩ := checked covered admitted
  exact result

/-- The CLI can fold audits of different DSL state types and layouts into
a homogeneous list of actual ledgers for both two- and three-token rules. -/
theorem Books.nil : Books [] caller images j receipts chunks := by simp [Books]

theorem Books.cons {src : Source} {others : List Source}
    (first : Archive caller images src.code src.base j receipts chunks)
    (rest : Books others caller images j receipts chunks) :
    Books (src :: others) caller images j receipts chunks := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact first
  · exact rest _ h

end FormalEVM.IR.Auto.Batch.Asset
