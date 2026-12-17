import FormalEVM.IR.Auto.Batch.PairService
import FormalEVM.IR.Auto.Batch.RoleSeed
import FormalEVM.DSL.Fixed.ProductBound

/-! Rules over successful observations, independent of any specific token
image. The same rule applies under any service law of the linked providers. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage Timed

namespace Timed

/-- Reserves are the three actual replies. The input used in pricing is
the received amount, which may differ from the transferFrom argument. -/
def ExchangeFlow (x y : σ → Nat) (fee scale : Nat) (s : σ) (f : World.Frame)
    (tr : Transcript) (_ : σ) : Prop :=
  let pool := f.owner.val
  let user := f.sender.val
  let amount := Surface.word f 0
  let minimum := Surface.word f 1
  ∃ first reserve last paid,
    tr = [(⟨x s,TokenPeer.interface .balanceOf,[pool]⟩,.returned [first]),
          (⟨y s,TokenPeer.interface .balanceOf,[pool]⟩,.returned [reserve]),
          Sends.ack ⟨x s,TokenPeer.interface .transferFrom,[user,pool,amount]⟩,
          (⟨x s,TokenPeer.interface .balanceOf,[pool]⟩,.returned [last]),
          Sends.ack ⟨y s,TokenPeer.interface .transfer,[user,paid]⟩] ∧
      first ≤ last ∧ 0 < paid ∧ minimum ≤ paid ∧ paid ≤ reserve ∧ (last = first → paid = 0) ∧
      DSL.Checked.ProductBound first reserve (last - first) paid last (reserve - paid) fee scale

def ExchangeRule (d : Endpoint σ) (x y : σ → Nat) (fee scale : Nat) :=
  ∀ s j f tr r, Dialogue.Shape (Remote.program d s j f) tr r →
    ExchangeFlow x y fee scale s f tr r.state

theorem exchangeBound {x y z q fee scale : Nat}
    (gain : x ≤ z) (rate : fee ≤ scale) (positive : 0 < scale)
    (denom : x * scale + (z - x) * fee ≠ 0)
    (quote : q = (z - x) * fee * y / (x * scale + (z - x) * fee)) :
    q ≤ y ∧ (z = x → q = 0) ∧ DSL.Checked.ProductBound x y (z - x) q z (y - q) fee scale := by
  have ok : DSL.Checked.div ((z - x) * fee * y) (x * scale + (z - x) * fee) = some q := by
    rw [DSL.Checked.div, ite_eq_right denom, quote]
  have le := ((DSL.Checked.div_product_iff ok q).mpr (Nat.le_refl _)).1
  exact ⟨le,by intro eq; simp [quote, eq],
    DSL.Checked.productBound (Nat.add_sub_of_le gain).symm (Nat.sub_add_cancel le)
    rate positive denom quote⟩

macro "verify_exchange " table:ident : tactic =>
  `(tactic| (
    intro a j f tr r
    rw [Dialogue.Shape.describe]
    describe_selected [$table]
    intro h
    unpack_dialogue h as req
    unfold ExchangeFlow
    simp only [Nat.zero_add, Nat.reduceAdd, Surface.message] at *
    refine ⟨_,_,_,_,req,?_,?_,?_,?_⟩
    · with_reducible assumption
    · with_reducible assumption
    · with_reducible assumption
    with_reducible refine exchangeBound ?_ ?_ ?_ ?_ ?_
    · with_reducible assumption
    · decide
    · decide
    -- Normalize only the successful Nat calculation. Do not reorder the
    -- checked operations in the DSL or cross a subtraction or division.
    · first
      | with_reducible assumption
      | simp only [Nat.mul_comm, Nat.add_comm] at *
        with_reducible assumption
    · first
      | exact Eq.refl _
      | simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]
        done))

end Timed

namespace PairHistory
def Flow (ds : List (Endpoint σ)) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) (header : Header) (flow : σ → World.Frame → Transcript → σ → Prop) :=
  d ∈ ds ∧ d.header = header ∧
  (∀ s j f tr res, Dialogue.Shape (Remote.program d s j f) tr res → flow s f tr res.state) ∧
  ∀ s j f o vs, Accepted ds slots pairs s j f o vs → Hit f d → o.exit.success = true →
    ∃ b, (Applied slots (project j f.owner) b (project o.pending f.owner) ∨
      PairWrites.effect slots pairs (PairReceipts.key d f) s b
        (project j f.owner) (project o.pending f.owner)) ∧
      flow s f (vs.map Calls.Visit.entryValue) b
end PairHistory

theorem PairCertificate.flow
    {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat} {d : Endpoint σ} {header : Header}
    {flow : σ → World.Frame → Transcript → σ → Prop}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (ordered : ∀ e ∈ ds, Dialogue.Ordered e) (mem : d ∈ ds)
    (abi : d.header = header)
    (rule : ∀ s j f tr res, Dialogue.Shape (Remote.program d s j f) tr res → flow s f tr res.state) :
    PairHistory.Flow ds slots pairs d header flow := by
  refine ⟨mem,abi,rule,?_⟩
  intro s j f o vs observed hit success
  obtain ⟨e,member,selected,_,res,shape,_,change⟩ := Calls.Observed.shapePost observed ordered success
  have same := uniqueSelector cert.routed member mem (Eq.trans (Eq.symm selected) hit)
  subst e
  refine ⟨res.state,?_,rule _ _ _ _ _ shape⟩
  rcases change with regular | ⟨e,inDs,chosen,updated⟩
  · exact .inl regular
  have same := uniqueSelector cert.routed inDs mem (Eq.trans (Eq.symm chosen) hit)
  subst e
  exact .inr updated

end FormalEVM.IR.Auto.Batch
