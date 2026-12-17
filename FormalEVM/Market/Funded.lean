import FormalEVM.Market.Universal
import FormalEVM.IR.Auto.ServiceFunds

/-! Discharge all per-frame ambient conditions from the initial ETH supply and
    code. The admission policy still requires payable requests, direct entries
    into the plan and ordinary (non-precompile) execution. -/
namespace FormalEVM.Market.Replay
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay

variable {lp exchange actions : List Nat} {boot body : EVM.Bytes} {base total : Nat}
  {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}

def Funded (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State) : Prop :=
  UniversalFor lp exchange actions boot body base total roots plan creator tokens j (fun _ _ => True)

theorem Universal.funded (h : Universal lp exchange actions boot body base total roots plan creator tokens j)
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (small : Funds.total j.ledger.balance < EVM.modulus)
    (safe : ∀ a, Funds.noDelegate (j.ledger.code a) = true) :
    Funded lp exchange actions boot body base total roots plan creator tokens j := by
  intro xs fit
  obtain ⟨qs,k,ran,_⟩ := ServiceRoots.certify installed linked (fun _ m => m) _ xs fit
  apply h xs
  refine (ServiceRoots.Checks.entries fit ran ?_).1
  intro q mem u f node _
  obtain ⟨paid,bound⟩ := (Funds.history small safe ran).2 q mem node
  exact ⟨f.owner.isLt,bound,u.ledger.state.timestamp.isLt,paid⟩

def FundedDeployments (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) : Prop :=
  ∀ {roots plan : List Bundle.Item} {creator : Address} {tokens : List Address} {j : State},
    Bundle.Installed plan j → (∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) →
    roots ⊆ plan → (∀ d ∈ roots, d.image = body ∧ d.post = EVM.Deployment.initial d.target.val d.access) →
    (∀ x ∈ tokens, TokenPeers.Origin x creator j) →
    Funds.total j.ledger.balance < EVM.modulus → (∀ a, Funds.noDelegate (j.ledger.code a) = true) →
    Funded lp exchange actions boot body base total roots plan creator tokens j

theorem Deployments.funded (h : Deployments lp exchange actions boot body base total) :
    FundedDeployments lp exchange actions boot body base total := by
  intro roots plan creator tokens j installed linked subset images origins
  exact (h installed linked subset images origins).funded installed linked

/-- Both tests run once, independent of the length and contents of the requests. -/
def fundingCheck (plan : List Bundle.Item) (rows : List (Address × Nat)) : Bool :=
  decide ((rows.map Prod.snd).sum < EVM.modulus) && plan.all (fun d => Funds.noDelegate d.image)

theorem Universal.withFunds (h : Universal lp exchange actions boot body base total roots plan creator tokens j)
    {l : Bundle.Ledger} (dep : Bundle.Deployed creator l plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (empty : ∀ a, l.code a = []) (rows : List (Address × Nat))
    (balances : l.balance = fun a => (rows.lookup a).getD 0)
    (checked : fundingCheck plan rows = true) :
    Universal lp exchange actions boot body base total roots plan creator tokens j ∧
    Funded lp exchange actions boot body base total roots plan creator tokens j := by
  simp only [fundingCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
  refine ⟨h,h.funded dep.installed linked ?_ (Funds.of_plan dep empty checked.2)⟩
  rw [dep.balances,balances]
  exact Nat.lt_of_le_of_lt (Funds.total_lookup_le rows) checked.1

end FormalEVM.Market.Replay
