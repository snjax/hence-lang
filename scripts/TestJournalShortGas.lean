import FormalEVM.CurveLP.Catalog
import FormalEVM.CurveLP.Text
import FormalEVM.IR.Auto.Batch.JournalPartition

/-! Actual LP bytecode. Each row starts from the same freshly deployed state.
    Gas here is the frame budget after transaction intrinsic costs. -/
namespace FormalEVM.TestJournalShortGas
open World World.Execution IR.Auto IR.Auto.Batch ServiceReplay

private def lp : Address := 303
private def tag (m : CurveLP.Method) := EVM.write 4 (CurveLP.selector m)
private def rename := tag .set_name ++ EVM.write 32 64 ++ EVM.write 32 64 ++
  EVM.write 32 3 ++ [97,98,99]
private def catalog := CurveLP.External.withKeys ⟨[],by decide⟩
private def partition := JournalReplay.partitionOf catalog lp DSL.CurveLP.program (CurveLP.selector .set_name)
private def covered := JournalReplay.coversWriter catalog lp (CurveLP.Accepts .set_name)

private def boundary (j : State) (data : Bytes) (need : Nat) (exit : Exit)
    (queries := false) : Bool := Id.run do
  let budgets := [0,1,need-1,need,need+1]
  let counts := if EVM.read 4 data == CurveLP.selector .set_name then (budgets.length,0)
    else if exit == .reverted [] then (0,budgets.length) else (0,0)
  -- Discard the first successful write so the retry sees the original state.
  let inputs := budgets.map fun g => JournalReplay.call 50 lp data g 1 (g != need)
  let some (calls,_) := driveJournal j inputs | return false
  if calls.map (·.frame.gas) != budgets then return false
  for q in calls do
    let gas := q.frame.gas
    let short := gas < need
    let child := queries && gas >= need-1
    let o := q.receipt
    if o.exit != (if short then .exception else exit) || o.gasLeft != gas-need ||
        o.observed.map (·.kind) != (if child then [.staticCall] else []) then return false
    -- A spent budget alone cannot distinguish OOG from a normal exit.
    -- The local prefix check deliberately stops at the first child.
    if LeafBudget.check q.entry q.frame {} != (short && !child) then return false
  return covered calls && partition calls == some counts

private def exercise : Bool := Id.run do
  let .created code post _ := Creation.run CurveLP.init ⟨0,101,lp,0,12000000,[]⟩ | return false
  -- The initial minter's owner() stub returns the authorized sender 50.
  let stub : Bytes := [0x60,50,0x5f,0x52,0x60,32,0x5f,0xf3]
  let j := Creation.activate lp code post {state := {},code := fun a => if a = 101 then stub else []} {}
  -- Include the selector alone and a head one byte short of the ABI minimum.
  for (bs,n) in [(tag .set_name,81),(rename.take 67,81),(tag .set_minter,81),
      (tag .transfer,81),(tag .balanceOf,81),([],93),(EVM.write 4 0xf8000000,45)] do
    if CurveLP.badFee (World.Pure.input (JournalReplay.call 50 lp bs n 1 true).frame) != n ||
        !boundary j bs n (.reverted []) then return false
  return boundary j (tag .totalSupply) 2193 (.returned (EVM.write 32 0)) &&
    boundary j (tag .minter) 2215 (.returned (EVM.write 32 101)) &&
    boundary j rename 20229 (.returned []) true

example : exercise = true := by native_decide

end FormalEVM.TestJournalShortGas
