import FormalEVM.IR.Auto.Batch.ProjectContinuation
import FormalEVM.DSL.Fixed.Balances

namespace TestProjectContinuation
open FormalEVM EVM DSL.Fixed DSL.Fixed.Concise IR IR.Auto Batch ProjectReplay ProjectNetwork
open World.Execution ServiceReplay

contract Earlier (s, msg) {
  state grants : Nat[address,address]
  external approve(spender : address, n : uint256) =>
    update s { grants[msg.sender,spender] = n }
}

set_option linter.unusedVariables false in
contract Later (s, msg) {
  state grants : Nat[address,address]
  view allowance(owner : address, spender : address) : uint256 =>
    s.grants owner spender
  external approve(spender : address, n : uint256) =>
    update s { grants[msg.sender,spender] = n }
}

-- Exercise the admission, execution and key tests with a slot counter and
-- a forwarding contract. Only the selectors come from the DSL fixtures.
private def counter (n : Nat) := write 3 0x5f5460 ++ write 1 n ++ write 3 0x015f55
private def relay := counter 1 ++ write 15 0x365f5f375f5f365f5f61012f5af100
private def updated := counter 2 ++ [0]
private def world : World.Execution.State :=
  {ledger := {
    «state» := {}
    code := fun x => if x = 303 then counter 1 ++ [0] else if x = 404 then relay else []
    nonce := fun x => if x = 404 then 19 else 0
    balance := fun x => if x = 404 then 77 else 0}}
private def item := ProjectReplay.peer world ⟨303,counter 1 ++ [0],none⟩
private def net := [item,ProjectReplay.peer world ⟨404,relay,none⟩]
private def tx (x : World.Address) (data : Bytes) (keep := true) : ServiceReplay.Request :=
  {frame := ⟨x,x,41,0,data,180000,false⟩, keep}
private def grant := write 4 0x095ea7b3 ++ write 32 42 ++ write 32 100
private def read := write 4 0xdd62ed3e ++ write 32 42 ++ write 32 41
private def played (ys : List ServiceReplay.Request) : Option (Nat × Nat × List PairScope.Key) := do
  let some (qs,k) := driveJournal world [tx 404 grant] | none
  let start := PairHistory.replaceImage item.target updated k {}
  let roots := net.map (snapshot start)
  guard (ServiceRoots.admission roots start ys)
  let some (rs,z) := driveJournal start ys | none
  let extra := prefixKeys Later.methods [0] [1] item rs
  let keys := prefixKeys Earlier.methods [] [0] item qs ++ extra
  guard (upgradeKeys Earlier.methods [] [0] extra item qs)
  guard (start.ledger.code 404 == relay && start.ledger.nonce 404 == 19 &&
    start.ledger.balance 404 == 77 && start.ledger.code 303 == updated)
  guard ((roots.map (fun (d : Proof.Bundle.Item) => d.post.current 0)) == [1,1])
  some (z.ledger.state.current 303 0,z.ledger.state.current 404 0,keys)

#guard played [] == some (1,1,[(404,42)])
#guard played [tx 303 read] == some (3,1,[(404,42),(42,41)])
#guard played [tx 404 read,tx 303 grant] == some (5,2,[(404,42),(42,41),(41,42)])
#guard played [tx 404 read false,tx 303 grant] == some (3,1,[(404,42),(42,41),(41,42)])
#guard played [tx 999 read] == none
#guard played [{tx 303 read with frame := {(tx 303 read).frame with codeAt := 404}}] == none
#guard played [{tx 303 read with frame := {(tx 303 read).frame with value := 1}}] == none

-- Exact argument order for a generated certificate over any linked project.
variable {σ τ : Type} {init rt code boot' : Bytes} {peers : Images} {roles : List (Nat × World.Address)}
    {txs : List Transaction} {p0 : Timed.Plan} {ctor : Constructor σ} {slots : σ → List Nat}
    {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop} {p : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (IR.Auto.Coverage.Group σ)}
    {r w : List Nat} {migrate : σ → τ} {previous current : List String}
    {slots' : τ → List Nat} {pairs' : τ → Nat → Nat → Nat} {safe' : τ → Prop}
    {p0' : Timed.Plan} {ctor' : Constructor τ} {p' : Bucket.Plan}
    {events' : List Event} {ds' : List (Endpoint τ)} {gs' : List (IR.Auto.Coverage.Group τ)}
    {r' w' : List Nat}

example
    (prior : ProjectNetwork.Certified init rt peers roles txs
      (main init rt p0 ctor slots pairs safe p events ds gs r w))
    (cert : PairCertificate init rt p0 ctor slots pairs safe p events ds gs r w)
    (m : PairHistory.Migration previous current slots slots' pairs pairs' safe safe' migrate)
    (next : PairCertificate boot' code p0' ctor' slots' pairs' safe' p' events' ds' gs' r' w')
    (checked : World.Execution.Coverage.accepts code = true) :
    ProjectNetwork.Certified init rt peers roles txs
      (continuation init rt p0 ctor slots pairs safe p events ds gs r w migrate code
        slots' pairs' safe' p' events' ds' gs' r' w') :=
  (prior.upgrade cert m).continueWith next checked

#print axioms ProjectNetwork.Certified.continueWith
#print axioms ProjectNetwork.Resume.chain
end TestProjectContinuation
