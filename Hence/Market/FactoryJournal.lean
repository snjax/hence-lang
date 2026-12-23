import Hence.Market.FactoryInputs
import Hence.IR.Auto.Batch.JournalCoverage
import Hence.IR.Auto.Batch.ProjectInputs

/-! One input file selects the deployments, factory calls and trading journal.
    Receipts and the ledger at the phase boundary are computed in Lean. -/
namespace Hence.Market.FactoryHistory
open IR.Auto IR.Auto.Batch World World.Execution

structure Scenario where
  opening : ValueReplay.Balances
  deployments : List (ProjectReplay.CreateInput × Nat)
  registrations : List (Address × Option ServiceReplay.Request)
  trades : List (Option ServiceReplay.Request)

/-- Construct the candidate receipt. FactoryStart checks each field, including
    payment, address, nonce, installed image and the exact closing balances. -/
private def launch (table : ValueReplay.Images) (funds : ValueReplay.Balances)
    (d : ProjectReplay.CreateInput) (price : Nat) : Option ValueReplay.Transaction := do
  guard d.input.isEmpty
  let (boot, _) ← table[d.index]?
  let .created code post gas := EVM.Deployment.run boot d.sender.val d.target.val 0 d.limit d.access | none
  guard (funds.any fun (a,n) => a == d.sender && decide (price * gas ≤ n))
  let balances := funds.map fun (a,n) => (a, if a == d.sender then n - price * gas else n)
  return ⟨some d.index,d.sender,d.target,[],d.limit,gas,d.now,.returned code,post.logs,[],0,price,balances,d.access⟩

variable (boot : EVM.Bytes) (net : FactorySeries.Profile) (raw : Scenario)

def materialize : Option Input := do
  let (last,_) ← raw.deployments.getLast?
  guard (last.target == net.owner && !raw.registrations.isEmpty && !raw.trades.isEmpty)
  let mut funds := raw.opening
  let mut rows := []
  for (d,price) in raw.deployments do
    let t ← launch (images boot net) funds d price
    funds := t.balances
    rows := t :: rows
  let assets := raw.deployments.dropLast.map (·.1.target)
  let issues ← raw.registrations.mapM fun (pool,item) => do
    let i ← item
    let some (.create n) := FactoryEntry.route net.cfg (Pure.input i.frame) | none
    if h : n < 2^160 then return (⟨⟨n,h⟩,pool,i⟩ : FactorySeries.Issue) else none
  let xs ← raw.trades.mapM id
  let who := Replay.Book.fromAddresses last.sender (issues.map (·.pool) ++ assets) xs
  return ⟨⟨raw.opening,rows.reverse,last.sender,assets,issues⟩,who,some xs⟩

def Selected : Prop :=
  ∃ i, materialize boot net raw = some i ∧ InputAudit boot net i

theorem selected (h : Supports boot net.cfg net.code net.boot net.runtime net.make)
    (ok : (materialize boot net raw).any (admitsInputs boot net) = true) :
    Selected boot net raw := by
  obtain ⟨i,eq,admit⟩ := (Option.any_eq_true _ _).mp ok
  exact ⟨i,eq,inputAudit (boot := boot) (net := net) (i := i) h admit⟩

/-- A registration contributes an entry only through the actual successful
    child CALL of a committed CREATE. No signature is credited by convention. -/
def inspect : Option JournalCoverage.Report := do
  let i ← materialize boot net raw
  let xs ← i.requests
  let sites := i.issues.map (·.pool)
  let j ← FactoryStart.run (images boot net) i.opening i.launches i.creator i.tokens net.owner net.code
  let k ← FactorySeries.run net j i.issues
  let mut current := j
  let mut hits := []
  for x in i.issues do
    let next ← FactorySeries.advance net current x
    let o ← LocalCreate.run (x.input.credit current) x.input.frame
    let [c] := o.observed | none
    guard (x.input.keep && o.exit.success && c.kind == .call 0 && c.frame.sender == net.owner &&
      c.frame.owner == x.pool && c.frame.value == 0 &&
      c.frame.data == IR.FactoryABI.setupData net.cfg x.asset.val && c.exit.success)
    hits := JournalCoverage.hit sites net.runtime next c.frame ++ hits
    current := next
  let p := DSL.Exchange.Full.program
  let r ← JournalCoverage.inspect sites net.runtime p.canonical p.receive.isSome k xs
  return {r with nested := (hits.reverse ++ r.nested).eraseDups}

def Covered : Prop := (inspect boot net raw).any JournalCoverage.Report.complete = true

end Hence.Market.FactoryHistory
