import FormalEVM.IR.Auto.Batch.PairDialogue
import FormalEVM.IR.Auto.Batch.GetterValues

/-! Link a local provider with a binary table to a mixed client. Provider
execution is total at arbitrary storage. A represented pre-state and key
coverage additionally give a DSL receipt and a represented post-state. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage
set_option maxHeartbeats 1400000

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat}
  {targets : σ → List Nat} {roles : List (List Header)} {images : List Bytes}

namespace PairHistory

/-- A direct-entry service needs a free gate at the actual child entry.
    The history proof supplies this fact, including after earlier callbacks. -/
def RespondsAt (guarded : Bool) (code : Bytes) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (safe : σ → Prop) (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) : Remote.EffectLaw :=
  fun caller req j f o =>
    j.ledger.code f.codeAt = code ∧ f.sender = caller ∧
    (∃ d ∈ ds, d.header = req.method ∧ Hit f d ∧
      Surface.params d.header (World.Pure.input f) = req.args) ∧
    ∀ live a, LP.Separate live → Covers ds r w live f →
      Ready live slots pairs safe a (project j f.owner) →
      (guarded = false → j.ledger.state.transient f.owner 0 = 0) →
      ∃ b, ReceiptAt guarded p events slots pairs ds (groups gs r w) j a f o b ∧
        Ready live slots pairs safe b (project o.pending f.owner)

abbrev Responds {σ : Type} := @RespondsAt σ true

open Timed in
def WithServices (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (targets : σ → List Nat) (images : List Bytes)
    (P : Remote.EffectLaw) :=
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
      Calls.Timeline P request.addr calls start receipts final chunks ∧
      Calls.Dialogues (fun t z => Linked request.addr start.ledger.code code
        (Ready live slots pairs safe) t z ∧ targets z = targets a)
        (Receipt p events slots pairs ds (groups gs r w)) (Accepted ds slots pairs)
        calls start a receipts final b chunks

end PairHistory

theorem PairCertificate.service {guarded : Bool} {hs : List Header}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (abi : hs.all (fun h => decide (h ∈ ds.map Endpoint.header)) = true)
    (policy : guarded = false → localRows gs = true := by intro h; contradiction) :
    Remote.Service (PairHistory.RespondsAt guarded code slots pairs safe p events ds gs r w) hs code := by
  intro images caller req j f o mem child native installed valid ran
  have image : j.ledger.code f.codeAt = code := by rw [child.imagesEq,installed]
  obtain ⟨d,here,header⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp abi _ mem))
  refine ⟨image,child.sender,⟨d,here,header,?_,by rw [header]; exact Local.childParams child valid⟩,?_⟩
  · simp only [Hit,header,FixedEntry.tag,Region.sig,World.Pure.input,child.abi,Remote.calldata,
      Proof.Inline.read_prefix,read_write]
    exact Nat.mod_eq_of_lt (methodID_lt _)
  intro live a sep scope pre free
  obtain ⟨classified,effect⟩ := PairHistory.dispatch cert policy (fun h busy => busy (free h))
    image native child.direct pre scope
  obtain ⟨b,step,post⟩ := PairHistory.close cert sep pre (effect o ran)
  exact ⟨b,⟨ran,classified,step⟩,post⟩

open Timed in
theorem PairCertificate.withServices {P : Remote.EffectLaw}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (serves : Remote.Supplies roles images) (effects : Remote.Services P roles images) :
    PairHistory.WithServices boot code plan ctor slots pairs safe p events ds gs r w targets images P := by
  intro req data runtime s fee peers op calls live deployed native direct sep scope installed
  obtain ⟨_,_,rfl,a,b,receipts,final,source,_,_,_,ran,path,_⟩ :=
    cert.withRoles fixed routes serves peers op calls live deployed native direct sep scope installed
  obtain ⟨chunks,visits,observed⟩ := callsWithDialoguesOf (w := PairHistory.Accepted ds slots pairs)
    (P := P)
    (fun _ _ _ _ _ entry step pins =>
      PairHistory.scan cert routes effects step (by rw [entry.2]; exact pins))
    (by
      intro j z f o t step fail
      cases step.transition with
      | abort _ back => exact back
      | commit _ _ _ _ _ _ _ out _ _ => rw [out] at fail; contradiction)
    path direct (installed a source)
  exact ⟨a,b,receipts,final,chunks,source,ran,visits,observed⟩

end FormalEVM.IR.Auto.Batch
