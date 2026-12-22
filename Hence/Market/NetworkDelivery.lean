import Hence.Market.Delivery
import Hence.Market.Participants

/-! Lift the full bytecode delivery to input histories on any linked installation.
    The standalone and concrete CREATE-plan verifiers share the same pool rule. -/
namespace Hence.Market
open IR.Auto IR.Auto.ServiceReplay Proof World World.Execution

def serviceSpec : ServiceRoots.Interface LP.Scope := Replay.historyInterface fun scope _ qs last =>
  ∃ u, Audit scope DSL.empty (qs.map (RecordedCall.pack Exchange.Invocation.mk)) u ∧
    DSL.Exchange.Valid u ∧ DSL.Ambient.Clean u ∧ Exchange.Represents scope last u

variable {lp base actions : List Nat} {boot body : EVM.Bytes}

theorem Delivery.rootRule (h : Delivery lp base actions boot body)
    (d : Bundle.Item) (same : d.image = body)
    (fresh : d.post = EVM.Deployment.initial d.target.val d.access) : serviceSpec.Rule d := by
  intro scope sep qs last record
  rw [same,h.image.2,fresh] at record
  have recorded : Market.Recorded scope d.target (EVM.Deployment.initial d.target.val d.access)
      (qs.map (RecordedCall.pack Exchange.Invocation.mk)) last := by repack_service record
  exact iterate (st := EVM.Deployment.initial d.target.val d.access) h.one
    DSL.Exchange.Valid.empty DSL.Ambient.clean_empty ((Exchange.Represents.empty _).same rfl)
    sep recorded

/-- The pool roots use the delivered runtime and fresh storage. A token audit
    requires its own origin. With bounded ETH and no delegation every finite
    list has a verified prefix and a reason for any first unexecuted request.
    A separated book also admits histories without a storage conflict branch. -/
def NetworkHistories (body : EVM.Bytes) : Prop :=
  ∀ {roots plan : List Bundle.Item} {creator : Address} {tokens : List Address} {j : State},
    Bundle.Installed plan j → (∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) →
    roots ⊆ plan → (∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) →
    (∀ x ∈ tokens, TokenPeers.Origin x creator j) →
    Replay.Universal serviceSpec.result roots plan creator tokens j ∧
    ServiceRoots.Decides plan j ∧
    (Funds.total j.ledger.balance < EVM.modulus → (∀ a, Funds.noDelegate (j.ledger.code a) = true) →
      Replay.Funded serviceSpec.result roots plan creator tokens j ∧
      Replay.CheckedInputs serviceSpec.result roots plan creator tokens j ∧
      ServiceRoots.Prefixes plan j (Replay.Results serviceSpec.result roots plan creator tokens j) ∧
      Replay.Book.Participants serviceSpec.result roots plan creator tokens j)

theorem Delivery.networks (h : Delivery lp base actions boot body) : NetworkHistories body := by
  intro roots plan creator tokens j installed linked subset images origins
  have models (d) (mem : d ∈ roots) := h.rootRule d (images d mem).1 (images d mem).2
  have all := Replay.universal (result := serviceSpec.result) installed linked subset models origins
  refine ⟨all, ServiceRoots.decideAdmission installed linked, fun small safe => ?_⟩
  have funded := all.funded installed linked small safe
  refine ⟨funded,funded.checkedInputs installed linked,ServiceRoots.prefixes installed linked funded,
    Replay.Book.participants installed linked subset models origins
      (fun d mem => (images d mem).1.trans h.image.2) ?_ small safe⟩
  rintro _ _ _ _ ⟨s,_,valid,_,rep⟩
  exact ⟨s,valid,rep⟩

end Hence.Market
