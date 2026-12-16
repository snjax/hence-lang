import FormalEVM.IR.Auto.Batch.PairRoles
import FormalEVM.IR.Auto.Batch.RoleDialogue

/-! A mixed storage layout may update one pair cell on a local method.
The same child list witnesses both successful source replay and the
balance equations for every observed ERC-20, across parent rollbacks. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage
set_option maxHeartbeats 1400000

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {live : LP.Scope}
  {targets : σ → List Nat} {roles : List (List Header)} {images : List Bytes}

namespace PairHistory
open Timed

def Accepted (ds : List (Endpoint σ)) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (a : σ) (j : State) (f : World.Frame) (o : Outcome) :=
  Calls.Observed ds (fun z =>
    Applied slots (project j f.owner) z (project o.pending f.owner) ∨
    ∃ d ∈ ds, Hit f d ∧ PairWrites.effect slots pairs (PairReceipts.key d f) a z
      (project j f.owner) (project o.pending f.owner)) a j f o

theorem scan {P : Remote.EffectLaw} {j : State} {a b : σ} {f : World.Frame} {o : Outcome}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (routes : Routes roles targets ds) (services : Remote.Services P roles images)
    (step : Receipt p events slots pairs ds (groups gs r w) j a f o b)
    (pinned : Remote.pins j.ledger.code (targets a) images = true) :
    ∃ vs, Calls.Scan P j.ledger.code f.owner o j [] vs ∧ Accepted ds slots pairs a j f o vs := by
  unfold Accepted
  refine scanClassified routes services step.classified step.actual pinned (fun _ h => .inl h) ?_
  intro d mem hit _ res eq ok
  cases step.transition with
  | abort failed => rw [failed] at ok; contradiction
  | @commit e inDs selected _ _ tr ans path output change _ =>
    have same := uniqueSelector cert.routed mem inDs (Eq.trans (Eq.symm hit) selected)
    rw [← same,eq] at path
    cases tr with
    | cons => contradiction
    | nil =>
      cases Option.some.inj path
      refine ⟨output,?_⟩
      rcases change with regular | write
      · exact .inl regular.2
      exact .inr ⟨e,inDs,selected,write.2.2⟩

def DialogueSeries (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (targets : σ → List Nat) (images : List Bytes) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation) (live : LP.Scope),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, Direct request.addr i.frame) →
    LP.Separate live → (∀ i ∈ calls, Covers ds r w live i.frame) →
    (∀ a, invoke ctor request (decode plan.types.length data) = .done a →
      Remote.pins (fun x => if x = request.addr then code else peers.code x) (targets a) images = true) →
    let start := Creation.activate request.addr runtime s peers op
    ∃ a b receipts final chunks, invoke ctor request (decode plan.types.length data) = .done a ∧
      series calls start = some (receipts,final) ∧
      Calls.Sessions request.addr calls start receipts final chunks ∧
      Calls.Dialogues (fun t z => Linked request.addr start.ledger.code code
        (Ready live slots pairs safe) t z ∧ targets z = targets a)
        (Receipt p events slots pairs ds (groups gs r w)) (Accepted ds slots pairs)
        calls start a receipts final b chunks ∧
      Calls.BalancedAt request.addr peers receipts final chunks

end PairHistory

open Timed in
theorem PairCertificate.dialogueSeries
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles images) (ok : Calls.checkRoles roles images = true) :
    PairHistory.DialogueSeries boot code plan ctor slots pairs safe p events ds gs r w targets images := by
  intro req data runtime s fee peers op calls live deployed native direct sep scope installed
  obtain ⟨_,_,rfl,a,b,receipts,final,source,_,_,_,ran,path,_⟩ :=
    cert.withRoles fixed routes serves peers op calls live deployed native direct sep scope installed
  obtain ⟨chunks,sessions,observed⟩ := callsWithDialoguesOf (w := PairHistory.Accepted ds slots pairs)
    (P := Calls.readOrToken)
    (fun _ _ _ _ _ entry step pins =>
      PairHistory.scan cert routes (Calls.checkedServices ok) step (by rw [entry.2]; exact pins))
    (by
      intro j z f o t step fail
      cases step.transition with
      | abort _ back => exact back
      | commit _ _ _ _ _ _ _ out _ _ => rw [out] at fail; contradiction)
    path direct (installed a source)
  refine ⟨a,b,receipts,final,chunks,source,ran,sessions,observed,Calls.Sessions.balancesAt sessions ?_⟩
  unfold Calls.AccountedAt
  intro rs addrs extra book observed keys start apart
  exact Calls.Sessions.replay sessions (start.reframe fun _ ne =>
    (Creation.others (code := runtime) (s := s) (peers := peers) (opening := op) ne).2.1)
    (Calls.enough apart)

end FormalEVM.IR.Auto.Batch
