import FormalEVM.IR.Auto.Batch.ServiceTrace

namespace FormalEVM.TestTreeBudget
open World World.Execution IR.Auto.Batch

private def pay (dest : UInt8) : Bytes :=
  [0x5f,0x5f,0x5f,0x5f,0x60,1,0x60,dest,0x5a,0xf1,0x50]

private def store : Bytes := [0x60,1,0x5f,0x55,0x60,1,0x60,1,0x55,0x00]

private def ledger (tail : Bytes) (leaf : Bytes := [0x60,1,0x5f,0x5d,0x00]) : State :=
  {ledger := {
    state := {}
    balance := fun a => if a == 21 then 100 else 0
    code := fun a => if a == 21 then pay 22 ++ tail else if a == 22 then pay 23 ++ [0] else leaf}}

private def frame (gas : Nat) : Frame := ⟨21,21,20,0,[],gas,false⟩

private def check (j : State) (f : Frame) (r : FrameReplay.Run) :=
  QueryBudget.service j f r.result r.children r.writes

private def exercise : Except String Unit := do
  let j := ledger store
  let f := frame 49000
  let some r := FrameReplay.run j f | throw "no trace"
  let [(.call 1,.frame jp fp op [(.call 1,.frame jc fc oc [] wc)] wp)] := r.children
    | throw "expected two paid edges"
  unless op.exit.success && oc.exit.success && op.pending.ledger.balance 23 == 1 &&
      oc.pending.ledger.state.transient 23 0 == 1 && r.result.observed.length == 2 &&
      r.result.exit == .exception && r.result.pending.ledger.balance 23 == 0 &&
      r.result.pending.ledger.balance 21 == 100 && r.result.pending.ledger.state.transient 23 0 == 0 do
    throw "incorrect payment or rollback"
  unless check j f r do throw "missing cause"
  if QueryBudget.rolledBack true j f r.result r.children r.writes then throw "changed query profile"
  let replace := fun kind c a w =>
    check j f {r with children := [(.call 1,.frame jp fp op [(kind,.frame jc c a [] w)] wp)]}
  if replace (.call 0) fc oc wc || replace (.call 1) {fc with data := [0]} oc wc ||
      replace (.call 1) fc {oc with gasLeft := oc.gasLeft+1} wc ||
      replace (.call 1) fc oc {} then throw "forged grandchild"
  if check j f {r with result := {r.result with observed := r.result.observed.reverse}} ||
      check j f {r with children := []} then throw "forged observation order"
  let kept := fun (k : Calls.Ledger Accounts) =>
    check j f {r with result := {r.result with pending := {j with ledger := k}}}
  if kept {j.ledger with balance := fun a => if a == 23 then 1 else j.ledger.balance a} then throw "forged balance"
  if kept {j.ledger with state := {transient := fun a _ => if a == 23 then 1 else 0}} then throw "forged transient"
  if kept {j.ledger with state := {current := fun a _ => if a == 21 then 1 else 0}} then
    throw "forged rollback"
  let g := frame 90000
  let some ok := FrameReplay.run j g | throw "missing retry"
  unless ok.result.exit.success && ok.result.pending.ledger.balance 23 == 1 &&
      ok.result.pending.ledger.state.current 21 0 == 1 && !check j g ok do throw "successful retry"
  for bad in [ledger [0x50], ledger store [0x50]] do
    let some failed := FrameReplay.run bad f | throw "missing fault"
    if check bad f failed then throw "underflow accepted"

-- A payable ABI request can in turn call another contract. Its amount is
-- checked by the DSL, independently of the replayed EVM call tree.
private def model (amount : Nat) : DSL.Service.Program := {
  base := {contract := {name := "Payer", methods := []}}
  methods := [⟨"pay",[],[],false,.finish [
    .rule {clause := .call ⟨.addr 22,⟨"forward",[],.bool,.nonpayable⟩,[],.abi,.closed⟩}
      (some (.lit amount))] []⟩] }

private def paid : Except String Unit := do
  let first := [0x63] ++ EVM.write 4 (EVM.methodID "forward()") ++
    [0x5f,0x52,0x5f,0x5f,0x60,4,0x60,28,0x60,1,0x60,22,0x5a,0xf1,0x50]
  let base := ledger store
  let code := fun (a : Address) =>
    if a == 21 then first ++ store
    else if a == 22 then pay 23 ++ [0x60,1,0x5f,0x52,0x60,32,0x5f,0xf3]
    else base.ledger.code a
  let j := {base with ledger := {base.ledger with code}}
  let f := {frame 49000 with data := EVM.write 4 (EVM.methodID "pay()")}
  let some r := FrameReplay.run j f | throw "missing paid call"
  let visit := fun n =>
    ServiceTrace.visit (model n) {slot := fun _ => none} EVM.methodID 3 [] [(21,[])]
      (.frame j f r.result r.children r.writes)
  unless r.result.exit == .exception && r.result.observed.length == 2 &&
      (← visit 1) == [(21,[])] do throw "paid service prefix"
  if (visit 2).toOption.isSome then throw "wrong DSL payment"

#guard (model 1).valid
#guard paid.toOption.isSome
#guard exercise.toOption.isSome
end FormalEVM.TestTreeBudget
