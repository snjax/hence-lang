import FormalEVM.IR.Auto.Batch.PairDialogue
import FormalEVM.IR.Auto.Batch.RoleSeed

/-! Lift a source rule to a paired client's dialogue history. The transcript
and the state written to the pool belong to the same accepted execution.
Interpreting balance replies as reserves still needs the representation and
separation conditions of the token history. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage Timed

namespace PairHistory
variable {σ : Type} (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
  (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
  (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
  (gs : List (Group σ)) (r w : List Nat) (targets : σ → List Nat) (images : List Bytes)

/-- Each successful call has the source post-state in the slot overlay.
Any additional pair write must use the cell of the selected endpoint. -/
def FlowHistory (d : Endpoint σ) (header : Header)
    (flow : σ → World.Frame → Transcript → σ → Prop) : Prop :=
  d ∈ ds ∧ d.header = header ∧
  (∀ s j f tr res, Dialogue.Shape (Remote.program d s j f) tr res → flow s f tr res.state) ∧
  PairCertificate boot code plan ctor slots pairs safe p events ds gs r w ∧
  DialogueSeries boot code plan ctor slots pairs safe p events ds gs r w targets images ∧
  ∀ s j f o vs, Accepted ds slots pairs s j f o vs → Hit f d → o.exit.success = true →
    ∃ b, (Applied slots (project j f.owner) b (project o.pending f.owner) ∨
      PairWrites.effect slots pairs (PairReceipts.key d f) s b
        (project j f.owner) (project o.pending f.owner)) ∧
      flow s f (vs.map Calls.Visit.entryValue) b

def SeedHistory (d : Endpoint σ) (name : String) (x y : σ → Nat)
    (book : σ → Nat → Nat) (supply : σ → Nat) : Prop :=
  FlowHistory boot code plan ctor slots pairs safe p events ds gs r w targets images d
    ⟨name,[.scalar .uint,.scalar .uint],[],false⟩ (SeedFlow x y book supply)

def SharesHistory (d : Endpoint σ) (name : String) (side : LiquiditySide) (x y : σ → Nat)
    (book : σ → Nat → Nat) (supply : σ → Nat) : Prop :=
  FlowHistory boot code plan ctor slots pairs safe p events ds gs r w targets images d
    ⟨name,[.scalar .uint,.scalar .uint,.scalar .uint],[],false⟩ (SharesFlow side x y book supply)

def LiquidityHistory (d : Endpoint σ) (name : String) (side : LiquiditySide)
    (x y lp supply : σ → Nat) : Prop :=
  FlowHistory boot code plan ctor slots pairs safe p events ds gs r w targets images d
    ⟨name,[.scalar .uint,.scalar .uint,.scalar .uint],[],false⟩ (LiquidityFlow side x y lp supply)

end PairHistory

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat}
  {targets : σ → List Nat} {roles : List (List Header)} {images : List Bytes}
  {d : Endpoint σ} {name : String} {side : LiquiditySide}
  {x y lp supply : σ → Nat} {book : σ → Nat → Nat}
  (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
  (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
  (serves : Remote.Supplies roles images) (ok : Calls.checkRoles roles images = true)
  (ordered : ∀ e ∈ ds, Dialogue.Ordered e) (mem : d ∈ ds)

include cert fixed routes serves ok ordered mem

theorem PairCertificate.flowHistory {header : Header}
    {flow : σ → World.Frame → Transcript → σ → Prop} (abi : d.header = header)
    (rule : ∀ s j f tr res, Dialogue.Shape (Remote.program d s j f) tr res → flow s f tr res.state) :
    PairHistory.FlowHistory boot code plan ctor slots pairs safe p events ds gs r w
      targets images d header flow := by
  refine ⟨mem,abi,rule,cert,cert.dialogueSeries fixed routes serves ok,?_⟩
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

theorem PairCertificate.seedHistory
    (abi : d.header = ⟨name,[.scalar .uint,.scalar .uint],[],false⟩)
    (rule : SeedRule d x y book supply) :
    PairHistory.SeedHistory boot code plan ctor slots pairs safe p events ds gs r w
      targets images d name x y book supply :=
  cert.flowHistory (flow := SeedFlow x y book supply) fixed routes serves ok ordered mem abi rule

theorem PairCertificate.sharesHistory
    (abi : d.header = ⟨name,[.scalar .uint,.scalar .uint,.scalar .uint],[],false⟩)
    (rule : SharesRule d side x y book supply) :
    PairHistory.SharesHistory boot code plan ctor slots pairs safe p events ds gs r w
      targets images d name side x y book supply :=
  cert.flowHistory (flow := SharesFlow side x y book supply) fixed routes serves ok ordered mem abi rule

theorem PairCertificate.liquidityHistory
    (abi : d.header = ⟨name,[.scalar .uint,.scalar .uint,.scalar .uint],[],false⟩)
    (rule : LiquidityRule d side x y lp supply) :
    PairHistory.LiquidityHistory boot code plan ctor slots pairs safe p events ds gs r w
      targets images d name side x y lp supply :=
  cert.flowHistory (flow := LiquidityFlow side x y lp supply) fixed routes serves ok ordered mem abi rule

end FormalEVM.IR.Auto.Batch
