import FormalEVM.CurveLP.Code
import FormalEVM.ThreePool.Code
import FormalEVM.ThreePool.Storage
import FormalEVM.IR.Auto.Batch.ProjectInputs
import FormalEVM.IR.Auto.Batch.JournalReplay
import FormalEVM.IR.Auto.Batch.ServiceLeaves

/-! Compare plain transaction receipts with a replay of the same clients and
    token contracts. Only the latter can establish a gas-limited prefix. -/
namespace FormalEVM.TestClientBudget
open World IR.Auto.Batch JournalReplay

private def images : ProjectReplay.Images :=
  [(ThreePool.init,ThreePool.code),(Token.init,Token.code),(CurveLP.init,CurveLP.code)]

private def boot : Option Deployment := do
  let coins : List Address := [401,402,403]
  let args := [101,401,402,403,303,100,4000000,0].flatMap (EVM.write 32)
  let creates ← ProjectReplay.materialize images ((coins.map fun a => ⟨1,101,a,[],12000000,1,[]⟩) ++
    [⟨2,101,303,[],12000000,1,[]⟩,⟨0,101,202,args,12000000,2,[]⟩])
  deploy images creates (⟨303,CurveLP.code,none⟩ :: coins.map fun a => ⟨a,Token.code,none⟩)

private def model : ProjectReplay.Model DSL.ThreePool.Pool :=
  {ctor := DSL.ThreePool.init, methods := DSL.ThreePool.methods, slots := ThreePool.storage}

-- Same ABI and physical layout. Miscompute the first payout as six instead of seven.
private def wrong : ProjectReplay.Model DSL.ThreePool.Pool :=
  {model with methods := model.methods.map fun d =>
    if d.header.canonical != "withdraw_admin_fees()" then d else
      {d with body := fun s => d.body {s with balances.x := s.balances.x + 1}}}

private def exercise : Except String Unit := do
  let some d := boot | throw "deployment"
  let give := call 101 401 (EVM.write 4 (EVM.methodID "transfer(address,uint256)") ++
    EVM.write 32 202 ++ EVM.write 32 7) 100000 3 true
  let payout := call 101 202 (EVM.write 4 (EVM.methodID "withdraw_admin_fees()"))
  let xs := [give, payout 80 4 true, payout 25000 5 true, payout 40853 6 true]
  let some (samples,_) := play d.entry xs | throw "execution"
  let [funded,short,paid,done] := samples.map Sample.tx | throw "receipts"
  let [query,token] := paid.children | throw "expected a partial payout"
  if short.result != .exception || !short.children.isEmpty || paid.result != .exception ||
      token.kind != .call 0 || token.result != .returned (EVM.write 32 1) || !paid.logs.isEmpty ||
      done.result != .returned [] || done.logs.length != 1 || done.children.take 2 != paid.children then
    throw "expected both failures to roll back before the successful retry"

  let (state,_) ← initializeBooks model (fun _ => []) d samples
  let routes := model.methods.map fun m => (EVM.methodID m.header.canonical,m)
  for t in [short,paid] do
    let .error "missing DSL child" := ProjectReplay.stepModel routes state t
      | throw "receipts alone cannot justify an incomplete dialogue"
  discard <| ProjectReplay.stepModel routes state done

  let pre := d.creates ++ [funded]
  let txs := pre ++ [short,paid,done]
  let replay := LeafReplay.firstDivergence [ServiceTrace.projectToken 1 txs] images
  if let some (i,msg) := replay model txs then throw s!"leaf replay {i} {msg}"
  if let some (i,msg) := ProjectReplay.firstDivergence images model txs then
    throw s!"client replay {i} {msg}"
  for (t,msg) in [
      ({paid with children := [query,{token with result := .returned (EVM.write 32 0)}]}, "call trace differs"),
      ({paid with result := .reverted []}, "exit differs"),
      ({paid with logs := done.logs}, "logs differ"),
      ({paid with used := paid.used - 1}, s!"call used {paid.used} gas"),
      ({done with input := EVM.write 4 (EVM.methodID "owner()")}, "exit differs")] do
    if replay model (pre ++ [t]) != some (pre.length + 1,msg) then throw s!"expected {msg}"
  for t in [paid,done] do
    if replay wrong (pre ++ [t]) != some (pre.length + 1,"DSL child differs") then
      throw "payout amount mismatch was not detected"

example : exercise.toOption.isSome = true := by native_decide

end FormalEVM.TestClientBudget
