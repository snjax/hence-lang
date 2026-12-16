import FormalEVM.IR.Auto.Batch.PairHistory
import FormalEVM.IR.Auto.Batch.Roles

/-! Resolve external execution for mixed tables using the exact post-deployment
images. The invariant below ties every continuation to constructor-selected
targets. This theorem does not assume that a token request succeeds. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage
set_option maxHeartbeats 1400000

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
  {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
  {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {live : LP.Scope}
  {targets : σ → List Nat} {roles : List (List Header)} {images : List Bytes}

namespace PairHistory

def WithRoles (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat)
    (targets : σ → List Nat) (images : List Bytes) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation) (live : LP.Scope),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, Direct request.addr i.frame) →
    LP.Separate live → (∀ i ∈ calls, Covers ds r w live i.frame) →
    (∀ a, Timed.invoke ctor request (decode plan.types.length data) = .done a →
      Remote.pins (fun x => if x = request.addr then code else peers.code x) (targets a) images = true) →
    request.value = 0 ∧ plan.acceptsLength data.length ∧ runtime = code ∧
    ∃ a b receipts final, Timed.invoke ctor request (decode plan.types.length data) = .done a ∧
      Timed.Exact (slots a) s ∧ safe a ∧ pairs a = (fun _ _ => 0) ∧
      series calls (Creation.activate request.addr runtime s peers op) = some (receipts,final) ∧
      Explains (fun t z => Linked request.addr (fun x => if x = request.addr then code else peers.code x)
        code (Ready live slots pairs safe) t z ∧ targets z = targets a)
        (Receipt p events slots pairs ds (groups gs r w))
        calls (Creation.activate request.addr runtime s peers op) a receipts final b ∧
      Linked request.addr (fun x => if x = request.addr then code else peers.code x)
        code (Ready live slots pairs safe) final b ∧ targets b = targets a ∧ DSL.Fixed.History ds a b

end PairHistory

theorem PairCertificate.withRoles
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w) :
    FixedPeers targets ds → Routes roles targets ds → Remote.Supplies roles images →
    PairHistory.WithRoles boot code plan ctor slots pairs safe p events ds gs r w targets images := by
  intro fixed routes providers
  intro request data runtime s fee peers op calls live deployed native direct sep scope pins
  obtain ⟨empty,len,img,a,source,exactSlots,valid,good,zero⟩ := cert.installed.deployed deployed
  subst runtime
  obtain ⟨image,current⟩ := Creation.activated (addr := request.addr) (code := code)
    (s := s) (peers := peers) (opening := op)
  have ready : PairHistory.Ready live slots pairs safe a s :=
    ⟨PairState.Represents.initial exactSlots zero (cert.disjoint a),valid,good,
      by rw [zero]; exact fun _ _ => (by decide : 0 < modulus)⟩
  let start := Creation.activate request.addr code s peers op
  have initial : PairHistory.Linked request.addr start.ledger.code code
      (PairHistory.Ready live slots pairs safe) start a :=
    ⟨⟨image,ready.same current⟩,rfl,rfl⟩
  have covered : SupportedSeries request.addr code
      (fun z t => PairHistory.Ready live slots pairs safe z t ∧ targets z = targets a) ds gs
      start.ledger.code calls := by
    apply SupportedSeries.ofDependencies routes
    intro i mem j z online same req used
    exact Remote.servesRouted providers (pins a source) (online.2.2 ▸ used)
  have preserved := fixed.stable a
  obtain ⟨receipts,final,b,ran,path,last,same⟩ := PairHistory.historyUnder
    (P := fun z => targets z = targets a) rfl (fun h => preserved.history h)
    cert initial native direct sep scope covered
  have reachable := PairHistory.source path
  exact ⟨empty,len,rfl,a,b,receipts,final,source,exactSlots,good,zero,ran,path,last,
    same,reachable⟩

end FormalEVM.IR.Auto.Batch
