import FormalEVM.IR.Auto.Batch.FlowCoverage

/-! A successful remote quote must use the same directed assets and rate
as an actual exchange. Both the reply bytes and the balance reads are
observations of the certified parent invocation. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage Timed

namespace Timed

def QuoteFlow (x y : σ → Nat) (fee scale : Nat) (s : σ) (f : World.Frame)
    (tr : Transcript) (values : List Nat) : Prop :=
  let pool := f.owner.val
  let amount := Surface.word f 0
  ∃ first reserve quoted,
    tr = [(⟨x s,TokenPeer.interface .balanceOf,[pool]⟩,.returned [first]),
          (⟨y s,TokenPeer.interface .balanceOf,[pool]⟩,.returned [reserve])] ∧
    values = [quoted] ∧
    DSL.Checked.ProductBound first reserve amount quoted (first + amount) (reserve - quoted) fee scale

def QuoteRule (d : Endpoint σ) (x y : σ → Nat) (fee scale : Nat) :=
  ∀ s j f tr r, Dialogue.Shape (Remote.program d s j f) tr r →
    r.state = s ∧ QuoteFlow x y fee scale s f tr r.values

theorem quoteBound {x y amount q fee scale : Nat} (rate : fee ≤ scale) (positive : 0 < scale)
    (denom : x * scale + amount * fee ≠ 0)
    (price : q = amount * fee * y / (x * scale + amount * fee)) :
    DSL.Checked.ProductBound x y amount q (x + amount) (y - q) fee scale := by
  have ok : DSL.Checked.div (amount * fee * y) (x * scale + amount * fee) = some q := by
    rw [DSL.Checked.div, ite_eq_right denom, price]
  have le := ((DSL.Checked.div_product_iff ok q).mpr (Nat.le_refl _)).1
  exact DSL.Checked.productBound rfl (Nat.sub_add_cancel le) rate positive denom price

/-- Two independently observed results for the same reserves and received
amount agree even if their post-states were calculated differently. -/
theorem samePrice {x y n a b x₁ y₁ x₂ y₂ fee scale : Nat}
    (left : DSL.Checked.ProductBound x y n a x₁ y₁ fee scale)
    (right : DSL.Checked.ProductBound x y n b x₂ y₂ fee scale) : a = b :=
  Nat.le_antisymm ((right.2 a).mp ((left.2 a).mpr (Nat.le_refl _)))
    ((left.2 b).mp ((right.2 b).mpr (Nat.le_refl _)))

macro "verify_quote " table:ident : tactic =>
  `(tactic| (
    intro a j f tr r
    rw [Dialogue.Shape.describe]
    describe_selected [$table]
    intro h
    unpack_dialogue h as req
    simp only [Surface.message] at *
    subst r
    refine ⟨rfl, _, _, _, req, rfl, ?_⟩
    with_reducible refine quoteBound ?_ ?_ ?_ ?_
    · decide
    · decide
    · first | with_reducible assumption
            | simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm] at *
              with_reducible assumption
    · first | exact Eq.refl _
            | simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm]))

end Timed

namespace PairHistory
variable {σ : Type}

structure Quote (σ : Type) where
  method : String
  exchange : String
  x : σ → Nat
  y : σ → Nat
  fee : Nat
  scale : Nat

def Quoted (ds : List (Endpoint σ)) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) (q : Quote σ) :=
  d ∈ ds ∧ d.header = ⟨q.method,[.scalar .uint],[.scalar .uint],true⟩ ∧
  (∃ e, Flow ds slots pairs e ⟨q.exchange,[.scalar .uint,.scalar .uint],[],false⟩
    (ExchangeFlow q.x q.y q.fee q.scale)) ∧
  QuoteRule d q.x q.y q.fee q.scale ∧
  ∀ s j f o vs, Accepted ds slots pairs s j f o vs → Hit f d → o.exit.success = true →
    ∃ values, o.exit = .returned (FrameProof.payload values) ∧
      QuoteFlow q.x q.y q.fee q.scale s f (vs.map Calls.Visit.entryValue) values

def remoteIds (gs : List (Group σ)) : List Nat :=
  gs.flatMap fun g => match g.mode with
    | .remote _ => g.indices
    | _ => []

def Quotes (ds : List (Endpoint σ)) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) :
    List Nat → List (Quote σ) → Prop
  | [], [] => True
  | i :: is, q :: rest =>
    (∃ d, ds[i]? = some d ∧ Quoted ds slots pairs d q) ∧ Quotes ds slots pairs is rest
  | _, _ => False

def CompleteQuotes (ds : List (Endpoint σ)) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (gs : List (Group σ)) (rules : List (Quote σ)) :=
  Quotes ds slots pairs (remoteIds gs) rules

end PairHistory

theorem PairCertificate.quoted
    {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat} {d e : Endpoint σ} {q : PairHistory.Quote σ}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (ordered : ∀ i ∈ ds, Dialogue.Ordered i) (mem : d ∈ ds)
    (abi : d.header = ⟨q.method,[.scalar .uint],[.scalar .uint],true⟩)
    (flow : PairHistory.Flow ds slots pairs e ⟨q.exchange,[.scalar .uint,.scalar .uint],[],false⟩
      (ExchangeFlow q.x q.y q.fee q.scale))
    (rule : QuoteRule d q.x q.y q.fee q.scale) :
    PairHistory.Quoted ds slots pairs d q := by
  refine ⟨mem,abi,⟨e,flow⟩,rule,?_⟩
  intro s j f o vs observed hit success
  obtain ⟨i,member,selected,_,res,shape,exit,_⟩ := Calls.Observed.shapePost observed ordered success
  have same := uniqueSelector cert.routed member mem (Eq.trans (Eq.symm selected) hit)
  subst i
  exact ⟨res.values,exit,(rule _ _ _ _ _ shape).2⟩

end FormalEVM.IR.Auto.Batch
