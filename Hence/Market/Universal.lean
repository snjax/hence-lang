import Hence.Market.AutoNetwork

/-! An input-quantified interface for installed instances. Distinct keys
    need distinct slots only on the actual footprint of each history. -/
namespace Hence.Market.Replay
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay DSL.Exchange.Full

variable {lp exchange actions : List Nat} {boot body : EVM.Bytes} {base total : Nat}
  {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}

def Deployments (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) : Prop :=
  ∀ {roots plan : List Bundle.Item} {creator : Address} {tokens : List Address} {j : State},
    Bundle.Installed plan j → (∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) →
    roots ⊆ plan → (∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) →
    (∀ x ∈ tokens, TokenPeers.Origin x creator j) →
    Universal (networkSpec lp exchange actions boot body base total).result roots plan creator tokens j

theorem Required.deployments (h : Required lp exchange actions boot body base total) :
    Deployments lp exchange actions boot body base total := by
  intro roots plan creator tokens j installed linked subset images origins
  exact universal (result := (networkSpec lp exchange actions boot body base total).result) installed linked subset
    (fun d m => h.networkRule d (images d m).1 (images d m).2) origins

structure NetworkCertified (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    : Prop extends Certified lp exchange actions boot body base total where
  networks : Deployments lp exchange actions boot body base total

theorem Required.withNetworks (h : Required lp exchange actions boot body base total) :
    NetworkCertified lp exchange actions boot body base total :=
  ⟨h.certify,h.deployments⟩

end Hence.Market.Replay
