import FormalEVM.IR.Auto.Batch.PairBooks
import FormalEVM.IR.Auto.Batch.LocalSeries

/-! Derive initial books from concrete provider creation and direct calls
(e.g. pre-approvals). The history prior to activation of the client and its
subsequent children share a single allowance scope for each provider. -/
namespace FormalEVM.IR.Auto.Batch.PairHistory
open EVM World.Execution FrameProof DSL.Fixed Coverage Timed Timed.Calls

variable {guarded : Bool} {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {P : Remote.EffectLaw}

def Origin (boot : Bytes) (ds : List (Endpoint σ)) (r w : List Nat)
    (caller : World.Address) (j : State) (x : World.Address) (live : LP.Scope) :=
  x ≠ caller ∧ World.Calls.precompile x = false ∧
  ∃ (req : Creation.Request) (data runtime : Bytes) (s : Storage.State) (fee : Nat)
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation)
      (rs : List Outcome) (final : State),
    req.addr = x ∧ Creation.run (boot ++ data) req = .created runtime s fee ∧
    (∀ i ∈ calls, Direct x i.frame) ∧ (∀ i ∈ calls, Covers ds r w live i.frame) ∧
    series calls (Creation.activate x runtime s peers op) = some (rs,final) ∧
    final.ledger.state.current x = j.ledger.state.current x

private theorem advance {aligned : State → (World.Address → σ) → Prop}
    {rs chunks b last x a} (h : StatementsBy aligned
      (ChangeAt guarded code slots pairs p events ds gs r w) rs chunks b last)
    (past : DSL.Fixed.History ds a (b x)) : DSL.Fixed.History ds a (last x) := by
  induction h generalizing a with
  | nil => exact past
  | @cons o _ vs _ b tentative _ within post tail ih =>
    apply ih
    unfold settle
    split
    · clear ih post tail
      induction within with
      | done => exact past
      | @step v rest before after last _ change _ _ more =>
        apply more
        unfold ChangeAt at change
        split at change
        · obtain ⟨_,receipt,rfl⟩ := change
          by_cases eq : x = v.frame.owner
          · subst x
            simpa only [↓reduceIte] using receipt.transition.advance past
          simpa only [eq,↓reduceIte] using past
        rw [change]
        exact past
    exact past

def AccountsFor (guarded : Bool) (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (caller : World.Address) (j : State)
    (receipts : List Outcome) (final : State) (chunks : List (List Calls.Visit)) :=
    ∀ extra : World.Address → List PairScope.Key,
      let keys := fun x => PairScope.scope (visitedKeys ds r w chunks extra x)
      let aligned := AtEntry guarded code slots pairs safe caller j.ledger.code (reached chunks) keys
      (∀ x, j.ledger.code x = code → LP.Separate (keys x)) →
      (∀ x, reached chunks x → j.ledger.code x = code → Origin boot ds r w caller j x (keys x)) →
      ∃ book last, aligned j book ∧
        (∀ x, reached chunks x → j.ledger.code x = code →
          ∃ (req : Creation.Request) (data : Bytes) (a : σ), req.addr = x ∧
            invoke ctor req (decode plan.types.length data) = .done a ∧
            DSL.Fixed.History ds a (book x) ∧ DSL.Fixed.History ds a (last x)) ∧
        StatementsBy aligned (ChangeAt guarded code slots pairs p events ds gs r w)
          receipts chunks book last ∧ aligned final last

def FromHistory (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (P : Remote.EffectLaw) :=
  ∀ ⦃caller calls j receipts final chunks⦄, Timeline P caller calls j receipts final chunks →
    AccountsFor true boot code plan ctor slots pairs safe p events ds gs r w
      caller j receipts final chunks

/-- Direct entry replays a timeline rooted at actual activation. It cannot
    consume a timeline with an arbitrary initial transient state. -/
def FromActivation (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (P : Remote.EffectLaw) :=
  ∀ ⦃caller calls receipts final chunks⦄ (runtime : Bytes) (s : Storage.State)
    (peers : World.Calls.Ledger Accounts) (op : Opening),
    let j := Creation.activate caller runtime s peers op
    Timeline P caller calls j receipts final chunks →
    AccountsFor false boot code plan ctor slots pairs safe p events ds gs r w
      caller j receipts final chunks

/-- Construct an initial representation from deployment and any prehistory.
The caller chooses the set of relevant accounts and keys once for the whole
series. Direct provider calls may add accounts not reached by a child. -/
theorem initialBooks (empty : σ)
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (localRows : IR.Auto.Coverage.NoPeers ds gs)
    (policy : guarded = false → Coverage.localRows gs = true)
    {caller : World.Address} {j : State} {active : Peers} {keys : World.Address → LP.Scope}
    (free : guarded = false → ∀ x, j.ledger.state.transient x 0 = 0)
    (sep : ∀ x, j.ledger.code x = code → LP.Separate (keys x))
    (origin : ∀ x, active x → j.ledger.code x = code → Origin boot ds r w caller j x (keys x)) :
    ∃ book, AtEntry guarded code slots pairs safe caller j.ledger.code active keys j book ∧
      ∀ x, active x → j.ledger.code x = code →
        ∃ (req : Creation.Request) (data : Bytes) (a : σ), req.addr = x ∧
          invoke ctor req (decode plan.types.length data) = .done a ∧ DSL.Fixed.History ds a (book x) := by
  classical
  have state (x : World.Address) : ∃ b : σ, active x → j.ledger.code x = code →
      (x ≠ caller ∧ (guarded = false → j.ledger.state.transient x 0 = 0) ∧
        Ready (keys x) slots pairs safe b (project j x)) ∧
      ∃ (req : Creation.Request) (data : Bytes) (a : σ), req.addr = x ∧
        invoke ctor req (decode plan.types.length data) = .done a ∧ DSL.Fixed.History ds a b := by
    by_cases used : active x ∧ j.ledger.code x = code
    · obtain ⟨ne,native,req,data,runtime,s,fee,peers,op,prior,rs,last,addr,created,
        direct,scope,ran,storage⟩ := origin x used.1 used.2
      subst x
      obtain ⟨_,_,_,a,b,_,_,init,_,_,_,actual,_,linked,past⟩ :=
        cert.totalAt policy peers op prior _ created native direct (sep _ used.2) scope (localRows _ _ _ _ _)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans ran))
      exact ⟨b,fun _ _ => ⟨⟨ne,fun h => free h _,linked.1.2.same storage.symm⟩,req,data,a,rfl,init,past⟩⟩
    exact ⟨empty,fun h k => False.elim (used ⟨h,k⟩)⟩
  let book := fun x => Classical.choose (state x)
  exact ⟨book,fun x seen image => (Classical.choose_spec (state x) seen image).1,
    fun x seen image => (Classical.choose_spec (state x) seen image).2⟩

private theorem replay (empty : σ)
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (localRows : IR.Auto.Coverage.NoPeers ds gs)
    (rule : Tracks code slots pairs safe p events ds gs r w P guarded)
    (policy : guarded = false → Coverage.localRows gs = true)
    {caller calls j receipts final chunks}
    (timeline : Timeline P caller calls j receipts final chunks)
    (free : guarded = false → ∀ x, j.ledger.state.transient x 0 = 0) :
    AccountsFor guarded boot code plan ctor slots pairs safe p events ds gs r w
      caller j receipts final chunks := by
  intro extra keys aligned sep origin
  obtain ⟨book,initial,createdAt⟩ := initialBooks empty cert localRows policy free sep origin
  obtain ⟨last,steps,ready⟩ := rule timeline extra book sep initial
  refine ⟨book,last,initial,?_,steps,ready⟩
  intro x seen image
  obtain ⟨req,data,a,addr,created,past⟩ := createdAt x seen image
  exact ⟨req,data,a,addr,created,past,advance (x := x) steps past⟩

theorem fromHistory (empty : σ)
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (localRows : IR.Auto.Coverage.NoPeers ds gs)
    (rule : Tracks code slots pairs safe p events ds gs r w P) :
    FromHistory boot code plan ctor slots pairs safe p events ds gs r w P := by
  intro caller calls j receipts final chunks timeline
  exact replay empty cert localRows rule (by simp) timeline (by simp)

theorem fromActivation (empty : σ)
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w false)
    (localRows : IR.Auto.Coverage.NoPeers ds gs)
    (rule : Tracks code slots pairs safe p events ds gs r w P false)
    (policy : Coverage.localRows gs = true) :
    FromActivation boot code plan ctor slots pairs safe p events ds gs r w P := by
  intro caller calls receipts final chunks runtime s peers op j timeline
  exact replay empty cert localRows rule (fun _ => policy) timeline (fun _ _ => rfl)

end FormalEVM.IR.Auto.Batch.PairHistory
