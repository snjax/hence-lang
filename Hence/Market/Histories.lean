import Hence.Market.LiveInputs
import Hence.IR.Auto.ServiceUniversal
import Hence.IR.Auto.ServiceFunds
import Hence.IR.Auto.ServiceRootInputs
import Hence.IR.Auto.TokenOrigins

/-! Input-quantified histories shared by the full Market model and the generated
    service verifier. The model supplies only the result for a single pool.
    Execution, admission, slot separation and token accounting are identical. -/
namespace Hence.Market.Replay
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay

/-- The full delivery and the slice checker prove different audit results.
    They must share the same admission and slot-separation predicates. -/
abbrev HistoryResult := LP.Scope → Bundle.Item → List RecordedCall → EVM.Storage.State → Prop

def historyInterface (result : HistoryResult) : ServiceRoots.Interface LP.Scope :=
  ⟨LP.Separate, Inputs, result⟩

def historyChecks (result : HistoryResult) :
    ServiceRoots.Checks (historyInterface result) where
  scope := scopeOf
  separate := keysOk
  admit := ambientOK
  valid := keysOk.sound
  allowed mem h := inputsOfMember mem (ambientOK.sound h)

variable {result : HistoryResult}
  {roots plan : List Bundle.Item} {j : State} {creator : Address} {tokens : List Address}

def domain (result : HistoryResult) :
    ServiceRoots.Checks.DomainRule (historyChecks result) where
  ambient u f := (Exchange.ambient u f).Valid
  covers := inputsOfMember

/-- One check per owner, computed on calls actually made, including calls
    that reverted or whose parents discarded the result. -/
def poolKeys (roots : List Bundle.Item) (qs : List RecordedCall) : Bool :=
  roots.all fun d => keysOk (ServiceRoots.Checks.footprint d.target qs)

def PoolConflict (roots : List Bundle.Item) (qs : List RecordedCall) : Prop :=
  ∃ d ∈ roots, Conflict (ServiceRoots.Checks.footprint d.target qs)

theorem poolKeys.conflict {qs} (bad : poolKeys roots qs = false) : PoolConflict roots qs := by
  obtain ⟨d,mem,fail⟩ := List.all_eq_false.mp bad
  exact ⟨d,mem,keysOk.conflict fail⟩

def TokenConflict (ks : List Token.Cell) : Prop :=
  ∃ a ∈ ks, ∃ b ∈ ks, a.slot = b.slot ∧ a.key ≠ b.key

def Results (result : HistoryResult)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State)
    (xs : List Request) : Prop :=
  let c := historyChecks result
  ∃ qs k, driveJournal j xs = some (qs,k) ∧
    qs.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
    k.ledger.code = j.ledger.code ∧ ServiceNetwork.Observed plan qs k ∧
    (∀ q ∈ qs, q.frame.codeAt = q.frame.owner ∧ Coverage.Network q.entry q.frame) ∧
    (if poolKeys roots qs then c.Projected roots plan j xs qs k else PoolConflict roots qs) ∧
    (∀ x ∈ tokens, let ks := TokenPeers.cells x creator [] qs
      if TokenPeers.separate ks then TokenPeers.Accounted x creator j qs k else TokenConflict ks)

/-- Vary the entry policy while keeping every execution and DSL guarantee identical. -/
def UniversalFor (result : HistoryResult)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State)
    (allowed : Domain) : Prop :=
  ∀ xs, ServiceRoots.Admits plan allowed Coverage.Ordinary j xs →
    Results result roots plan creator tokens j xs

def Universal (result : HistoryResult)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State) : Prop :=
  let c := historyChecks result
  UniversalFor result roots plan creator tokens j
    (c.ReachableDomain (domain result) roots)

theorem universal (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (subset : roots ⊆ plan) (rules : ∀ d ∈ roots, (historyInterface result).Rule d)
    (origins : ∀ x ∈ tokens, TokenPeers.Origin x creator j) :
    Universal result roots plan creator tokens j := by
  intro xs fit
  obtain ⟨qs,k,ran,ordered,code,seen,all,models⟩ :=
    ServiceRoots.Checks.universal (historyChecks result)
      (domain result) installed linked subset rules fit
  refine ⟨qs,k,ran,ordered,code,seen,all,?_,?_⟩
  · split
    · next ok => exact models fun d m => keysOk.sound (List.all_eq_true.mp ok d m)
    · next bad => exact poolKeys.conflict (Bool.eq_false_iff.mpr bad)
  · intro x m
    dsimp only
    split
    · next ok =>
      exact TokenPeers.fromOrigin (origins x m) ran (fun q h => (all q h).1)
        (TokenPeers.separate.sound ok)
    · next bad => exact TokenPeers.separate.conflict bad

def Funded (result : HistoryResult)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State) : Prop :=
  UniversalFor result roots plan creator tokens j (fun _ _ => True)

theorem Universal.funded (h : Universal result roots plan creator tokens j)
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (small : Funds.total j.ledger.balance < EVM.modulus)
    (safe : ∀ a, Funds.noDelegate (j.ledger.code a) = true) :
    Funded result roots plan creator tokens j := by
  intro xs fit
  obtain ⟨qs,k,ran,_⟩ := ServiceRoots.certify installed linked (fun _ m => m) _ xs fit
  apply h xs
  refine (ServiceRoots.Checks.entries fit ran ?_).1
  intro q mem u f node _
  obtain ⟨paid,bound⟩ := (Funds.history small safe ran).2 q mem node
  exact ⟨f.owner.isLt,bound,u.ledger.state.timestamp.isLt,paid⟩

/-- Both tests run once, independent of the length and contents of the requests. -/
def fundingCheck (plan : List Bundle.Item) (rows : List (Address × Nat)) : Bool :=
  decide ((rows.map Prod.snd).sum < EVM.modulus) && plan.all (fun d => Funds.noDelegate d.image)

theorem fundingCheck.sound {l : Bundle.Ledger} (dep : Bundle.Deployed creator l plan j)
    (empty : ∀ a, l.code a = []) (rows : List (Address × Nat))
    (balances : l.balance = fun a => (rows.lookup a).getD 0)
    (checked : fundingCheck plan rows = true) :
    Funds.total j.ledger.balance < EVM.modulus ∧
      ∀ a, Funds.noDelegate (j.ledger.code a) = true := by
  simp only [fundingCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
  refine ⟨?_,Funds.of_plan dep empty checked.2⟩
  rw [dep.balances,balances]
  exact Nat.lt_of_le_of_lt (Funds.total_lookup_le rows) checked.1

theorem Universal.withFunds (h : Universal result roots plan creator tokens j)
    {l : Bundle.Ledger} (dep : Bundle.Deployed creator l plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary)
    (empty : ∀ a, l.code a = []) (rows : List (Address × Nat))
    (balances : l.balance = fun a => (rows.lookup a).getD 0)
    (checked : fundingCheck plan rows = true) :
    Universal result roots plan creator tokens j ∧
    Funded result roots plan creator tokens j := by
  obtain ⟨small,safe⟩ := fundingCheck.sound dep empty rows balances checked
  exact ⟨h,h.funded dep.installed linked small safe⟩

def CheckedInputs (result : HistoryResult)
    (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address) (j : State) : Prop :=
  ∀ xs, ServiceRoots.admission plan j xs = true →
    Results result roots plan creator tokens j xs

theorem Funded.checkedInputs (h : Funded result roots plan creator tokens j)
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) :
    CheckedInputs result roots plan creator tokens j :=
  fun xs pass => h xs ((ServiceRoots.decideAdmission installed linked xs).mp pass)

theorem withCheckedInputs
    (h : Universal result roots plan creator tokens j ∧
      Funded result roots plan creator tokens j)
    (installed : Bundle.Installed plan j)
    (linked : ∀ d ∈ plan, ServiceNetwork d plan j Coverage.Ordinary) :
    Universal result roots plan creator tokens j ∧
    Funded result roots plan creator tokens j ∧
    CheckedInputs result roots plan creator tokens j :=
  ⟨h.1,h.2,h.2.checkedInputs installed linked⟩

end Hence.Market.Replay
