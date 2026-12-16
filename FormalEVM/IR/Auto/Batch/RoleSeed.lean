import FormalEVM.IR.Auto.Batch.RoleShares

/-! Initial liquidity with shares held locally. The two acknowledged calls,
the supply and every share balance belong to the same successful step. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof

def SeedFlow (x y : σ → Nat) (book : σ → Nat → Nat) (supply : σ → Nat)
    (s : σ) (f : World.Frame) (tr : Transcript) (b : σ) : Prop :=
  let ax := Surface.word f 0
  let ay := Surface.word f 1
  let pool := f.owner.val
  let user := f.sender.val
  tr = [Sends.ack ⟨x s,TokenPeer.interface .transferFrom,[user,pool,ax]⟩,
        Sends.ack ⟨y s,TokenPeer.interface .transferFrom,[user,pool,ay]⟩] ∧
    supply s = 0 ∧ 0 < ax ∧ 0 < ay ∧ supply b = ax ∧
    SharesUpdate .add user ax (book s) (book b)

def SeedRule (d : Endpoint σ) (x y : σ → Nat) (book : σ → Nat → Nat) (supply : σ → Nat) :=
  ∀ s j f tr r, Dialogue.Shape (Remote.program d s j f) tr r →
    SeedFlow x y book supply s f tr r.state

/-- Zero local supply does not imply empty token reserves. The transcript
specifies requests and replies. Interpreting these as token movements requires
the representation and separation conditions of DialogueSeries. -/
def SeedHistory (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) (ds : List (Endpoint σ))
    (d : Endpoint σ) (name : String) (x y : σ → Nat)
    (book : σ → Nat → Nat) (supply : σ → Nat) : Prop :=
  d ∈ ds ∧ d.header = ⟨name,[.scalar .uint,.scalar .uint],[],false⟩ ∧
  SeedRule d x y book supply ∧
  ∃ encode inv router events groups ready,
    Certified init rt plan ctor encode inv router events ds groups ready ∧
    DialogueSeries init rt plan ctor targets codes ds router groups encode ready ∧
    ∀ s j f o vs, Calls.Accepted ds encode s j f o vs → Hit f d → o.exit.success = true →
      ∃ b, Applied encode (project j f.owner) b (project o.pending f.owner) ∧
        SeedFlow x y book supply s f (vs.map Calls.Visit.entryValue) b

theorem Certified.seedHistory
    {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}
    {d : Endpoint σ} {name : String} {x y supply : σ → Nat} {book : σ → Nat → Nat}
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles codes) (ok : Calls.checkRoles roles codes = true)
    (ordered : ∀ e ∈ ds, Dialogue.Ordered e) (mem : d ∈ ds)
    (header : d.header = ⟨name,[.scalar .uint,.scalar .uint],[],false⟩)
    (rule : SeedRule d x y book supply) :
    SeedHistory init rt plan ctor targets codes ds d name x y book supply := by
  refine ⟨mem,header,rule,_,_,_,_,_,_,cert,cert.dialogueSeries fixed routes serves ok,?_⟩
  intro s j f o vs observed hit success
  obtain ⟨e,member,selected,_,r,shape,_,applied⟩ := observed.shapePost ordered success
  cases cert.runtime.unique member mem (selected.symm.trans hit)
  exact ⟨r.state,applied,rule _ _ _ _ _ shape⟩

macro "verify_seed " table:ident : tactic =>
  `(tactic| (
    intro a j f tr r
    rw [Dialogue.Shape.describe]
    describe_selected [$table]
    intro h
    unpack_dialogue h as req
    subst r
    unfold SeedFlow
    -- Compare distinct symbolic ABI words without reducing calldata reads.
    simp only [Nat.zero_add, Nat.reduceAdd, Surface.message] at *
    generalize Surface.word f 0 = x, Surface.word f 1 = y at *
    refine ⟨req, ?_, ?_, ?_, ?_, ?_⟩
    · with_reducible assumption
    · with_reducible assumption
    · with_reducible assumption
    · simp_all only [Nat.zero_add]
    · exact Eq.refl _))

end FormalEVM.IR.Auto.Batch.Timed
