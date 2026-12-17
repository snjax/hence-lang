import FormalEVM.Market.RootPolicy
import FormalEVM.Market.LiveInputs
import FormalEVM.IR.Auto.ServiceAuto
import FormalEVM.IR.Auto.TokenPeers
import FormalEVM.IR.Auto.Batch.FundedInputs

/-! Discharge the input obligations of interleaved, installed pool histories.
    A compiler witness supplies the ABI policy, never the scope or the results. -/
namespace FormalEVM.Market.Replay
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay DSL.Exchange.Full

def checks (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) :
    ServiceRoots.Checks (networkSpec lp exchange actions boot body base total) where
  scope := scopeOf
  separate := keysOk
  admit := ambientOK
  valid := keysOk.sound
  allowed mem h := inputsOfMember mem (ambientOK.sound h)

variable {lp exchange actions : List Nat} {boot body : EVM.Bytes} {base total : Nat}
  {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}
  {workload : Option (List Request)} {balances : Batch.ValueReplay.Balances}

def test (c : ServiceRoots.Checks (networkSpec lp exchange actions boot body base total))
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address)
    (j : State) (workload : Option (List Request)) (balances : Batch.ValueReplay.Balances) : Bool :=
  match workload.bind (JournalTree.collect j) with
  | none => false
  | some (qs,k,trees) => c.cached roots plan qs trees && TokenPeers.deployed creator tokens j qs &&
      balances.all fun (a,n) => k.ledger.balance a == n

/-- Pool histories and token histories share the same credited entries,
    actual execution, rollbacks and fee-adjusted closing ledger. -/
def Joint (c : ServiceRoots.Checks (networkSpec lp exchange actions boot body base total))
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address)
    (j : State) (workload : Option (List Request)) (balances : Batch.ValueReplay.Balances) : Prop :=
  ∃ xs qs k, workload = some xs ∧ driveJournal j xs = some (qs,k) ∧
    c.Projected roots plan j xs qs k ∧ tokens ≠ [] ∧
    (∀ x ∈ tokens, TokenPeers.Certified x creator [] (DSL.Examples.Token.deployed creator.val) j qs k) ∧
    ∀ p ∈ balances, k.ledger.balance p.1 = p.2

theorem joint (c : ServiceRoots.Checks (networkSpec lp exchange actions boot body base total))
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (subset : roots ⊆ plan) (rules : ∀ d ∈ roots, (networkSpec lp exchange actions boot body base total).Rule d)
    (pass : test c roots plan creator tokens j workload balances = true) :
    Joint c roots plan creator tokens j workload balances := by
  unfold test at pass
  split at pass
  · contradiction
  next qs k trees played =>
    obtain ⟨xs,inputs,collected⟩ := Option.bind_eq_some_iff.mp played
    have ran := (JournalTree.sound collected).1
    rw [c.cached_eq collected] at pass
    simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pass
    obtain ⟨used,peers⟩ := TokenPeers.deployed.sound ran pass.1.2
    exact ⟨xs,qs,k,inputs,ran,c.project installed linked subset rules ran pass.1.1,used,peers,pass.2⟩

def Automatic (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address)
    (j : State) (workload : Option (List Request)) (balances : Batch.ValueReplay.Balances) : Prop :=
  let c := checks lp exchange actions boot body base total
  Joint c roots plan creator tokens j workload balances ∧
    ∀ xs book, test c roots plan creator tokens j (some xs) book = true →
      Joint c roots plan creator tokens j (some xs) book

theorem automatic (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (subset : roots ⊆ plan) (rules : ∀ d ∈ roots, (networkSpec lp exchange actions boot body base total).Rule d)
    (pass : test (checks lp exchange actions boot body base total)
      roots plan creator tokens j workload balances = true) :
    Automatic lp exchange actions boot body base total roots plan creator tokens j workload balances :=
  ⟨joint _ installed linked subset rules pass, fun _ _ => joint _ installed linked subset rules⟩

end FormalEVM.Market.Replay
