import FormalEVM.IR.Auto.Batch.PairDialogue
import FormalEVM.IR.Auto.Batch.RoleProduct

/-! Lift method rules over external balances to mixed-table contracts.
The scope covers local pair reads and writes throughout the same series
that witnesses the actual token balances, including failed calls. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat}
  {targets : σ → List Nat} {roles : List (List Header)} {images : List Bytes}

namespace PairHistory
open Timed

def SettlementHistory (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (targets : σ → List Nat) (images : List Bytes)
    (d : Endpoint σ) (property : Calls.Property σ) : Prop :=
  d ∈ ds ∧
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation) (live : LP.Scope),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, Direct request.addr i.frame) →
    LP.Separate live → (∀ i ∈ calls, Covers ds r w live i.frame) →
    (∀ a, invoke ctor request (decode plan.types.length data) = .done a →
      Remote.pins (fun x => if x = request.addr then code else peers.code x) (targets a) images = true) →
    let start := Creation.activate request.addr runtime s peers op
    runtime = code ∧
    ∃ a b receipts final chunks, invoke ctor request (decode plan.types.length data) = .done a ∧
      series calls start = some (receipts,final) ∧
      Calls.Sessions request.addr calls start receipts final chunks ∧
      Calls.Dialogues (fun t z => Linked request.addr start.ledger.code code
        (Ready live slots pairs safe) t z ∧ targets z = targets a)
        (Receipt p events slots pairs ds (groups gs r w)) (Accepted ds slots pairs)
        calls start a receipts final b chunks ∧
      Calls.Verified property d request.addr peers calls a receipts chunks

def ProductHistory (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (targets : σ → List Nat) (images : List Bytes)
    (d : Endpoint σ) (name : String) (input output : σ → Nat) (fee scale : Nat) :=
  d.header = ⟨name,[.scalar .uint,.scalar .uint],[],false⟩ ∧
  SettlementHistory boot code plan ctor slots pairs safe p events ds gs r w targets images d
    (Product input output fee scale)

end PairHistory

open Timed
variable {d : Endpoint σ}

theorem PairCertificate.settlements {property : Calls.Property σ}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles images) (ok : Calls.checkRoles roles images = true)
    (ordered : ∀ e ∈ ds, Dialogue.Ordered e)
    (rule : Calls.Rule code p ds gs slots events targets images d property) :
    PairHistory.SettlementHistory boot code plan ctor slots pairs safe p events ds gs r w
      targets images d property := by
  refine ⟨rule.1,?_⟩
  intro req data runtime s fee peers op calls live deployed native direct sep scope installed
  obtain ⟨_,_,rfl,_⟩ := cert.installed.deployed deployed
  obtain ⟨a,b,receipts,final,chunks,source,ran,sessions,steps,balances⟩ :=
    cert.dialogueSeries fixed routes serves ok peers op calls live deployed native direct sep scope installed
  refine ⟨rfl,a,b,receipts,final,chunks,source,ran,sessions,steps,?_⟩
  unfold Calls.Verified
  intro rs ns extra book observed start apart
  obtain ⟨_,_,_,facts⟩ := balances extra book start apart
  exact steps.everyOf (fun _ _ h => h.2) (fun _ _ _ _ _ h => ⟨_,h⟩)
    (sessions.historical facts) direct (installed a source) ordered cert.routed rule

theorem PairCertificate.productHistory
    {name : String} {input output : σ → Nat} {fee scale : Nat}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles images) (ok : Calls.checkRoles roles images = true)
    (ordered : ∀ e ∈ ds, Dialogue.Ordered e)
    (header : d.header = ⟨name,[.scalar .uint,.scalar .uint],[],false⟩)
    (rule : ProductRule code p ds gs slots events targets images d input output fee scale) :
    PairHistory.ProductHistory boot code plan ctor slots pairs safe p events ds gs r w
      targets images d name input output fee scale :=
  ⟨header,cert.settlements fixed routes serves ok ordered rule⟩

end FormalEVM.IR.Auto.Batch
