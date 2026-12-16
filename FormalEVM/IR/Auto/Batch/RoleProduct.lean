import FormalEVM.DSL.Fixed.ProductBound
import FormalEVM.IR.Auto.Batch.SettlementHistory
import FormalEVM.IR.Auto.SelectDialogue

/-! Optional external balance rules. The fee and the roles are supplied
by a property independent of the compiler's payment and pricing plan. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof Calls

/-- The spent and received amounts are the actual changes to the trader
and pool, with all arithmetic in Nat. No cancellation by truncated subtraction. -/
def Product (input output : σ → Nat) (fee scale : Nat) : Calls.Property σ :=
  fun a opening f o => ∀ x y : World.Address, input a = x.val → output a = y.val →
    x ≠ y → f.sender ≠ f.owner ∧
    let n := Surface.word f 0
    let minimum := Surface.word f 1
    let pool := f.owner.val
    let user := f.sender.val
    let before := balance opening
    let after := balance o.pending
    ∃ paid, 0 < paid ∧ minimum ≤ paid ∧
      after x user + n = before x user ∧ after y user = before y user + paid ∧
      after x pool = before x pool + n ∧ after y pool + paid = before y pool ∧
      DSL.Checked.ProductBound (before x pool) (before y pool) n paid
        (after x pool) (after y pool) fee scale

abbrev ProductRule (rt : Bytes) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (encode : σ → List Nat) (events : List Event)
    (targets : σ → List Nat) (codes : List Bytes) (d : Endpoint σ)
    (input output : σ → Nat) (fee scale : Nat) :=
  Rule rt router ds groups encode events targets codes d (Product input output fee scale)

def ProductHistory (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (targets : σ → List Nat) (codes : List Bytes) (ds : List (Endpoint σ))
    (d : Endpoint σ) (name : String) (input output : σ → Nat) (fee scale : Nat) :=
  d.header = ⟨name,[.scalar .uint,.scalar .uint],[],false⟩ ∧
  SettlementHistory init rt plan ctor targets codes ds d (Product input output fee scale)

theorem Certified.productHistory
    {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {roles : List (List Header)} {codes : List Bytes}
    {d : Endpoint σ} {name : String} {input output : σ → Nat} {fee scale : Nat}
    (cert : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles codes) (ok : Calls.checkRoles roles codes = true)
    (ordered : ∀ e ∈ ds, Dialogue.Ordered e)
    (header : d.header = ⟨name,[.scalar .uint,.scalar .uint],[],false⟩)
    (rule : ProductRule rt router ds groups encode events targets codes d input output fee scale) :
    ProductHistory init rt plan ctor targets codes ds d name input output fee scale :=
  ⟨header,cert.settlements fixed routes serves ok ordered rule⟩

theorem maxSettlement {x y userX userY x' y' userX' userY' amount minimum fee scale paid : Nat}
    (spent : amount ≤ userX ∧ userX' = userX - amount)
    (payout : userY' = userY + paid)
    (deposit : x' = x + amount)
    (limit : paid ≤ y)
    (withdraw : y' = y - paid)
    (pos : 0 < paid)
    (requested : minimum ≤ paid)
    (rate : fee ≤ scale)
    (positive : 0 < scale)
    (defined : x * scale + amount * fee ≠ 0)
    (quot : paid = amount * fee * y / (x * scale + amount * fee)) :
    ∃ p, 0 < p ∧ minimum ≤ p ∧ userX' + amount = userX ∧ userY' = userY + p ∧
      x' = x + amount ∧ y' + p = y ∧ DSL.Checked.ProductBound x y amount p x' y' fee scale := by
  have out : y' + paid = y := by rw [withdraw, Nat.sub_add_cancel limit]
  exact ⟨paid, pos, requested, by rw [spent.2, Nat.sub_add_cancel spent.1], payout, deposit, out,
    DSL.Checked.productBound deposit out rate positive defined quot⟩

/-- One projection for the two reserve reads, collection, reread and payment.
No price law, token names, or endpoint indices are built into this step. -/
theorem measuredExchange {pool x y trader : World.Address} {first reserve last amount paid : Nat}
    {before after : World.Address → Nat → Nat} {tr : Transcript}
    (separate : x ≠ y)
    (left : ∀ who : World.Address, Tracks pool x who.val tr →
      FlowBalance pool x who.val tr (before x who.val) (after x who.val))
    (right : ∀ who : World.Address, Tracks pool y who.val tr →
      FlowBalance pool y who.val tr (before y who.val) (after y who.val))
    (shape : tr =
      [(⟨x.val,TokenPeer.interface .balanceOf,[pool.val]⟩,.returned [first]),
       (⟨y.val,TokenPeer.interface .balanceOf,[pool.val]⟩,.returned [reserve]),
       Sends.ack ⟨x.val,TokenPeer.interface .transferFrom,[trader.val,pool.val,amount]⟩,
       (⟨x.val,TokenPeer.interface .balanceOf,[pool.val]⟩,.returned [last]),
       Sends.ack ⟨y.val,TokenPeer.interface .transfer,[trader.val,paid]⟩])
    (gain : last = first → paid = 0) (positive : 0 < paid) :
    trader ≠ pool ∧
    (first = before x pool.val ∧ last = before x pool.val + amount ∧
      after x pool.val = before x pool.val + amount) ∧
    (reserve = before y pool.val ∧ paid ≤ before y pool.val ∧
      after y pool.val = before y pool.val - paid) ∧
    (amount ≤ before x trader.val ∧ after x trader.val = before x trader.val - amount) ∧
    after y trader.val = before y trader.val + paid := by
  subst tr
  have src := left pool (by track_balance [])
  -- In a self-transfer the two balance reads agree, regardless of amount.
  have other : trader ≠ pool := by
    intro same
    subst trader
    normalize_balances [separate, Ne.symm separate] at src
    exact (Nat.ne_of_gt positive) (gain (by omega))
  have dst := right pool (by track_balance [])
  have userIn := left trader (by track_balance [])
  have userOut := right trader (by track_balance [])
  normalize_balances [separate, Ne.symm separate, other, Ne.symm other] at src, dst, userIn, userOut
  exact ⟨other,src,dst,userIn,userOut⟩

macro "verify_product " table:ident " with " fields:ident images:ident : tactic =>
  `(tactic| (
    refine ⟨List.getElem_mem _,?_⟩
    intro routed a s opening j f o world visits addresses pins hit accepted paid
    unfold Product
    intro x y first second separate
    have same : ∀ c ∈ $images, c = Token.code := by
      unfold $images
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true]
      repeat' first | exact True.intro | apply And.intro | rfl
    have left := pinnedToken (token := x) pins same (by unfold $fields; simp [first])
    have right := pinnedToken (token := y) pins same (by unfold $fields; simp [second])
    select_routed_dialogue result, facts using routed hit accepted [$table]
    unpack_dialogue facts as trace
    unfold $fields at addresses
    simp only [List.cons.injEq, and_true] at addresses
    simp only [Surface.message, addresses, first, second, Nat.zero_add] at trace
    obtain ⟨other, src, dst, userIn, userOut⟩ :=
      measuredExchange (before := balance opening) (after := balance o.pending)
        separate (fun who => paid x left who.val) (fun who => paid y right who.val) trace
        (by intro eq; simp only [eq, Nat.sub_self, Nat.zero_mul, Nat.zero_div]; done)
        (by with_reducible assumption)
    refine ⟨other,?_⟩
    obtain ⟨start, closingRead, deposit⟩ := src
    obtain ⟨reserve, enough, remaining⟩ := dst
    clear trace
    simp only [start, closingRead, reserve, Nat.add_sub_cancel_left, Nat.zero_add] at *
    with_reducible refine maxSettlement userIn userOut deposit enough remaining ?_ ?_ ?_ ?_ ?_ ?_
    · with_reducible assumption
    · with_reducible assumption
    · decide
    · decide
    · with_reducible assumption
    · exact Eq.refl _))

end FormalEVM.IR.Auto.Batch.Timed
