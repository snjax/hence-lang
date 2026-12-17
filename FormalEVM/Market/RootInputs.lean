import FormalEVM.Market.Funded
import FormalEVM.IR.Auto.ServiceRootInputs

/-! Instantiation of the network input checker for service histories. The
    arbitrary-input theorem and the concrete witness use the same decision.
    Reuse the existing accepted journal rather than replaying it twice. -/
namespace FormalEVM.Market.Replay
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay

variable {lp exchange actions : List Nat} {boot body : EVM.Bytes} {base total : Nat}
  {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}

def CheckedInputs (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State) : Prop :=
  ∀ xs, ServiceRoots.admission plan j xs = true →
    Results lp exchange actions boot body base total roots plan creator tokens j xs

theorem Funded.checkedInputs (h : Funded lp exchange actions boot body base total roots plan creator tokens j)
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) :
    CheckedInputs lp exchange actions boot body base total roots plan creator tokens j :=
  fun xs pass => h xs ((ServiceRoots.decideAdmission installed linked xs).mp pass)

def CheckedDeployments (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) : Prop :=
  ∀ {roots plan : List Bundle.Item} {creator : Address} {tokens : List Address} {j : State},
    Bundle.Installed plan j → (∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) →
    roots ⊆ plan → (∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) →
    (∀ x ∈ tokens, TokenPeers.Origin x creator j) →
    Funds.total j.ledger.balance < EVM.modulus → (∀ a, Funds.noDelegate (j.ledger.code a) = true) →
    CheckedInputs lp exchange actions boot body base total roots plan creator tokens j

theorem FundedDeployments.checkedInputs (h : FundedDeployments lp exchange actions boot body base total) :
    CheckedDeployments lp exchange actions boot body base total :=
  fun installed linked subset images origins small safe =>
    (h installed linked subset images origins small safe).checkedInputs installed linked

theorem withCheckedInputs
    (h : Universal lp exchange actions boot body base total roots plan creator tokens j ∧
      Funded lp exchange actions boot body base total roots plan creator tokens j)
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) :
    Universal lp exchange actions boot body base total roots plan creator tokens j ∧
    Funded lp exchange actions boot body base total roots plan creator tokens j ∧
    CheckedInputs lp exchange actions boot body base total roots plan creator tokens j :=
  ⟨h.1,h.2,h.2.checkedInputs installed linked⟩

theorem Automatic.withAdmission {workload : Option (List Request)} {balances : Batch.ValueReplay.Balances}
    (h : Automatic lp exchange actions boot body base total roots plan creator tokens j workload balances)
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) :
    Automatic lp exchange actions boot body base total roots plan creator tokens j workload balances ∧
      ServiceRoots.Decides plan j ∧ workload.any (ServiceRoots.admission plan j) = true := by
  have decides := ServiceRoots.decideAdmission installed linked
  refine ⟨h,decides,?_⟩
  obtain ⟨xs,qs,k,inputs,played,projected,_⟩ := h.1
  rw [inputs]
  exact (decides xs).mpr (ServiceRoots.Checks.entries projected.1.roots played (fun _ _ => trivial)).1

end FormalEVM.Market.Replay
