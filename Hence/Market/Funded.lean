import Hence.Market.Universal
import Hence.IR.Auto.ServiceFunds

/-! Discharge all per-frame ambient conditions from the initial ETH supply and
    code. The admission policy still requires payable requests, direct entries
    into the plan and ordinary (non-precompile) execution. -/
namespace Hence.Market.Replay
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay

variable {lp exchange actions : List Nat} {boot body : EVM.Bytes} {base total : Nat}
  {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}

def FundedDeployments (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) : Prop :=
  ∀ {roots plan : List Bundle.Item} {creator : Address} {tokens : List Address} {j : State},
    Bundle.Installed plan j → (∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) →
    roots ⊆ plan → (∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) →
    (∀ x ∈ tokens, TokenPeers.Origin x creator j) →
    Funds.total j.ledger.balance < EVM.modulus → (∀ a, Funds.noDelegate (j.ledger.code a) = true) →
    Funded (networkSpec lp exchange actions boot body base total).result roots plan creator tokens j

theorem Deployments.funded (h : Deployments lp exchange actions boot body base total) :
    FundedDeployments lp exchange actions boot body base total := by
  intro roots plan creator tokens j installed linked subset images origins
  exact (h installed linked subset images origins).funded installed linked
