import FormalEVM.IR.Auto.Batch.RoleLiquidity

/-! Proportional liquidity with a local share register. The balance queries
and both transfers belong to the same successful execution as the update. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof

/-- Check the entire function, including all holders other than the caller.
Withdrawal must be exact even though subtraction on Nat is truncated. -/
def SharesUpdate (side : LiquiditySide) (user n : Nat) (opening closing : Nat → Nat) : Prop :=
  match side with
  | .add => closing = fun k => if k = user then opening user + n else opening k
  | .remove => n ≤ opening user ∧
      closing = fun k => if k = user then opening user - n else opening k

def SharesFlow (side : LiquiditySide) (x y : σ → Nat) (book : σ → Nat → Nat) (supply : σ → Nat)
    (s : σ) (f : World.Frame) (tr : Transcript) (b : σ) : Prop :=
  let n := Surface.word f 0
  let pool := f.owner.val
  let user := f.sender.val
  ∃ rx ry ax ay,
    tr = (⟨x s,TokenPeer.interface .balanceOf,[pool]⟩,.returned [rx]) ::
         (⟨y s,TokenPeer.interface .balanceOf,[pool]⟩,.returned [ry]) ::
         (match side with
          | .add =>
            [Sends.ack ⟨x s,TokenPeer.interface .transferFrom,[user,pool,ax]⟩,
             Sends.ack ⟨y s,TokenPeer.interface .transferFrom,[user,pool,ay]⟩]
          | .remove =>
            [Sends.ack ⟨x s,TokenPeer.interface .transfer,[user,ax]⟩,
             Sends.ack ⟨y s,TokenPeer.interface .transfer,[user,ay]⟩]) ∧
    0 < supply s ∧ 0 < n ∧
    LiquidityTerms side n (Surface.word f 1) (Surface.word f 2) ax ay (supply s) (supply b) ∧
    SharesUpdate side user n (book s) (book b) ∧
    LiquidityRounded side (n*rx) (supply s) ax ∧ LiquidityRounded side (n*ry) (supply s) ay

def SharesRule (d : Endpoint σ) (side : LiquiditySide) (x y : σ → Nat)
    (book : σ → Nat → Nat) (supply : σ → Nat) :=
  ∀ s j f tr r, Dialogue.Shape (Remote.program d s j f) tr r →
    SharesFlow side x y book supply s f tr r.state

/-- The history retains the actual storage representation and child executions.
The rounded amounts refer to balance replies. Equating them to token storage
still requires the representation and key separation of DialogueSeries. -/
def SharesHistory (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) (ds : List (Endpoint σ))
    (d : Endpoint σ) (name : String) (side : LiquiditySide) (x y : σ → Nat)
    (book : σ → Nat → Nat) (supply : σ → Nat) : Prop :=
  d ∈ ds ∧ d.header = ⟨name,[.scalar .uint,.scalar .uint,.scalar .uint],[],false⟩ ∧
  SharesRule d side x y book supply ∧
  ∃ encode inv router events groups ready,
    Certified init rt plan ctor encode inv router events ds groups ready ∧
    DialogueSeries init rt plan ctor targets codes ds router groups encode ready ∧
    ∀ s j f o vs, Calls.Accepted ds encode s j f o vs → Hit f d → o.exit.success = true →
      ∃ b, Applied encode (project j f.owner) b (project o.pending f.owner) ∧
        SharesFlow side x y book supply s f (vs.map Calls.Visit.entryValue) b

theorem Certified.sharesHistory
    {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}
    {d : Endpoint σ} {name : String} {side : LiquiditySide} {x y supply : σ → Nat}
    {book : σ → Nat → Nat}
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles codes) (ok : Calls.checkRoles roles codes = true)
    (ordered : ∀ e ∈ ds, Dialogue.Ordered e) (mem : d ∈ ds)
    (header : d.header = ⟨name,[.scalar .uint,.scalar .uint,.scalar .uint],[],false⟩)
    (rule : SharesRule d side x y book supply) :
    SharesHistory init rt plan ctor targets codes ds d name side x y book supply := by
  refine ⟨mem,header,rule,_,_,_,_,_,_,cert,cert.dialogueSeries fixed routes serves ok,?_⟩
  intro s j f o vs observed hit success
  obtain ⟨e,member,selected,_,r,shape,_,applied⟩ := observed.shapePost ordered success
  cases cert.runtime.unique member mem (selected.symm.trans hit)
  exact ⟨r.state,applied,rule _ _ _ _ _ shape⟩

macro "verify_shares " table:ident : tactic =>
  `(tactic| (
    intro a j f tr r
    rw [Dialogue.Shape.describe]
    describe_selected [$table]
    intro h
    unpack_dialogue h as req
    subst r
    unfold SharesFlow
    refine ⟨_, _, _, _, req, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.pos_of_ne_zero (by with_reducible assumption)
    · with_reducible assumption
    · simp only [LiquidityTerms]
      simp only [Nat.zero_add, Nat.reduceAdd] at *
      repeat' first | with_reducible apply And.intro | with_reducible assumption | exact True.intro
    · simp only [SharesUpdate, Surface.message] at *
      try refine And.intro (by with_reducible assumption) ?_
      exact Eq.refl _
    all_goals with_reducible
      first
      | exact liquidityUp (by assumption)
      | exact liquidityDown (by assumption)))

end FormalEVM.IR.Auto.Batch.Timed
