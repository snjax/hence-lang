import FormalEVM.DSL.Fixed.Sends
import FormalEVM.IR.Auto.Batch.RoleDialogue
import FormalEVM.IR.Auto.SelectDialogue

/-! Proportional liquidity changes, relative to the current source supply
and the two balance responses in this very execution. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof

inductive LiquiditySide where | add | remove

/-- Least sufficient deposit or greatest allowable withdrawal over all naturals. -/
def LiquidityRounded (side : LiquiditySide) (n d q : Nat) : Prop :=
  match side with
  | .add => n ≤ q*d ∧ ∀ z, z < q → z*d < n
  | .remove => q*d ≤ n ∧ ∀ z, q < z → n < z*d

def LiquidityTerms (side : LiquiditySide) (n first second ax ay supply result : Nat) :=
  match side with
  | .add => ax ≤ first ∧ ay ≤ second ∧ result = supply + n
  | .remove => n ≤ supply ∧ 0 < ax ∧ 0 < ay ∧ first ≤ ax ∧ second ≤ ay ∧ result = supply - n

def LiquidityFlow (side : LiquiditySide) (x y lp supply : σ → Nat) (s : σ) (f : World.Frame)
    (tr : Transcript) (b : σ) : Prop :=
  let n := Surface.word f 0
  let pool := f.owner.val
  let user := f.sender.val
  ∃ rx ry ax ay,
    tr = (⟨x s,TokenPeer.interface .balanceOf,[pool]⟩,.returned [rx]) ::
         (⟨y s,TokenPeer.interface .balanceOf,[pool]⟩,.returned [ry]) ::
         (match side with
          | .add =>
            [Sends.ack ⟨x s,TokenPeer.interface .transferFrom,[user,pool,ax]⟩,
             Sends.ack ⟨y s,TokenPeer.interface .transferFrom,[user,pool,ay]⟩,
             Sends.ack ⟨lp s,TokenPeer.interface .transfer,[user,n]⟩]
          | .remove =>
            [Sends.ack ⟨lp s,TokenPeer.interface .transferFrom,[user,pool,n]⟩,
             Sends.ack ⟨x s,TokenPeer.interface .transfer,[user,ax]⟩,
             Sends.ack ⟨y s,TokenPeer.interface .transfer,[user,ay]⟩]) ∧
    0 < supply s ∧ 0 < n ∧
    LiquidityTerms side n (Surface.word f 1) (Surface.word f 2) ax ay (supply s) (supply b) ∧
    LiquidityRounded side (n*rx) (supply s) ax ∧ LiquidityRounded side (n*ry) (supply s) ay

def LiquidityRule (d : Endpoint σ) (side : LiquiditySide) (x y lp supply : σ → Nat) :=
  ∀ s j f tr r, Dialogue.Shape (Remote.program d s j f) tr r →
    LiquidityFlow side x y lp supply s f tr r.state

/-- The accepted steps use the same state representation and child visits as the
deployment certificate. Interpreting replies as asset balances still requires
the initial token representation and separation in DialogueSeries. -/
def LiquidityHistory (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) (ds : List (Endpoint σ))
    (d : Endpoint σ) (name : String) (side : LiquiditySide) (x y lp supply : σ → Nat) : Prop :=
  d ∈ ds ∧ d.header = ⟨name,[.scalar .uint,.scalar .uint,.scalar .uint],[],false⟩ ∧
  LiquidityRule d side x y lp supply ∧
  ∃ encode inv router events groups ready,
    Certified init rt plan ctor encode inv router events ds groups ready ∧
    DialogueSeries init rt plan ctor targets codes ds router groups encode ready ∧
    ∀ s j f o vs, Calls.Accepted ds encode s j f o vs → Hit f d → o.exit.success = true →
      ∃ b, Applied encode (project j f.owner) b (project o.pending f.owner) ∧
        LiquidityFlow side x y lp supply s f (vs.map Calls.Visit.entryValue) b

theorem Certified.liquidityHistory
    {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}
    {d : Endpoint σ} {name : String} {side : LiquiditySide} {x y lp supply : σ → Nat}
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles codes) (ok : Calls.checkRoles roles codes = true)
    (ordered : ∀ e ∈ ds, Dialogue.Ordered e) (mem : d ∈ ds)
    (header : d.header = ⟨name,[.scalar .uint,.scalar .uint,.scalar .uint],[],false⟩)
    (rule : LiquidityRule d side x y lp supply) :
    LiquidityHistory init rt plan ctor targets codes ds d name side x y lp supply := by
  refine ⟨mem,header,rule,_,_,_,_,_,_,cert,cert.dialogueSeries fixed routes serves ok,?_⟩
  intro s j f o vs observed hit success
  obtain ⟨e,member,selected,_,r,shape,_,applied⟩ := observed.shapePost ordered success
  cases cert.runtime.unique member mem (selected.symm.trans hit)
  exact ⟨r.state,applied,rule _ _ _ _ _ shape⟩

theorem liquidityUp {n d : Nat} (positive : d ≠ 0) :
    LiquidityRounded .add n d (n / d + (1 - 1 / (n - n / d * d + 1))) := by
  have pos := Nat.pos_of_ne_zero positive
  rw [← Nat.mod_eq_sub_div_mul]
  by_cases h : n % d = 0
  · have eq := Nat.mod_add_div n d
    rw [h,Nat.zero_add,Nat.mul_comm] at eq
    simp only [h,Nat.zero_add,Nat.div_one,Nat.sub_self,Nat.add_zero]
    exact ⟨Nat.le_of_eq eq.symm,fun _ hr => Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hr pos) eq⟩
  · have nz := Nat.pos_of_ne_zero h
    rw [Nat.div_eq_of_lt (show 1 < n % d + 1 from Nat.succ_lt_succ nz), Nat.sub_zero]
    have cover := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (n / d))
    rw [Nat.mod_eq_sub_div_mul] at nz
    exact ⟨Nat.le_of_lt cover, fun _ hr =>
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.le_of_lt_succ hr)) (Nat.lt_of_sub_pos nz)⟩

theorem liquidityDown {n d : Nat} (positive : d ≠ 0) :
    LiquidityRounded .remove n d (n / d) :=
  ⟨Nat.div_mul_le_self _ _, fun _ hr => (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero positive)).mp hr⟩

-- Rewrite Shape before introducing the hypothesis. Otherwise Lean can
-- unfold the entire endpoint and evaluate the symbolic arithmetic.
macro "verify_liquidity " table:ident : tactic =>
  `(tactic| (
    intro a j f tr r
    rw [Dialogue.Shape.describe]
    describe_selected [$table]
    intro h
    unpack_dialogue h as req
    subst r
    unfold LiquidityFlow
    refine ⟨_, _, _, _, req, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.pos_of_ne_zero (by with_reducible assumption)
    · with_reducible assumption
    · simp only [LiquidityTerms]
      simp only [Nat.zero_add, Nat.reduceAdd] at *
      repeat' first | with_reducible apply And.intro | with_reducible assumption | exact True.intro
    all_goals with_reducible
      first
      | exact liquidityUp (by assumption)
      | exact liquidityDown (by assumption)))

end FormalEVM.IR.Auto.Batch.Timed
