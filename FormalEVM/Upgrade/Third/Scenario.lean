import FormalEVM.Upgrade.Third.Migration

/- Executable regression, separate from the universal migration proofs.
   Each row starts a new transaction with fresh gas accounting. -/
namespace FormalEVM.Upgrade.Third.Scenario
open World World.Execution

def admin : Address := 100
def alice : Address := 101
def bob : Address := 102
def pool : Address := 1024

def check (j : State) (who : Address) (r : Request) (args : List Nat)
    (expect : Exit) (target : Address) (readOnly : Bool := false) : Option State := do
  let data := EVM.write 4 r.id ++ args.flatMap (EVM.write 32)
  let f : Frame := ⟨pool,pool,who,0,data,100000,readOnly⟩
  let a ← Execution.run (Proxy.start j.ledger) f
  guard (a.exit = expect)
  let [observed] := a.observed | none
  guard (observed.kind = .delegateCall ∧ observed.frame.owner = pool ∧
    observed.frame.sender = who ∧ observed.frame.codeAt = target)
  return a.pending

def readWord (n : Nat) : Exit := .returned (EVM.write 32 n)

def scenario : Option Unit := do
  let v1 := Proxy.sample.first
  let v2 := Proxy.sample.second
  let j ← launch Proxy.sample admin pool {state := {}}
  let j ← check j admin (.legacy .setLimit) [alice.val,99] (.returned []) v1
  let j ← check j admin (.legacy .setLimit) [bob.val,8] (.returned []) v1
  let j ← check j admin .rebase [] (.reverted []) v1
  let j ← check j admin (.legacy .upgrade) [] (.returned []) v1
  let j ← check j alice (.legacy .consume) [9] (.returned []) v2
  let j ← check j bob (.legacy .available) [alice.val] (readWord 90) v2 true
  let j ← check j bob .report [alice.val] (.reverted []) v2 true
  let j ← check j bob .rebase [] (.reverted []) v2
  let j ← check j admin .rebase [] (.reverted []) v2 true
  guard (j.ledger.state.current pool 1 = admin.val)
  let j ← check j admin .rebase [] (.returned []) v2
  guard (j.ledger.state.current pool 1 = 2^160 + admin.val)
  let j ← check j admin .rebase [] (.reverted []) v2
  let j ← check j bob .report [alice.val] (readWord 9000) v2 true
  let j ← check j alice (.legacy .consume) [91] (.reverted []) v2
  let j ← check j alice (.legacy .consume) [90] (.returned []) v2
  let j ← check j bob .report [alice.val] (readWord 99000) v2 true
  let j ← check j bob (.legacy .available) [alice.val] (readWord 0) v2 true
  let j ← check j alice (.legacy .available) [bob.val] (readWord 8) v2 true
  let _ ← check j alice .report [bob.val] (readWord 0) v2 true

#guard scenario.isSome

end FormalEVM.Upgrade.Third.Scenario
