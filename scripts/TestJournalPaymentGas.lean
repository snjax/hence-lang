import FormalEVM.CurveLP.Code
import FormalEVM.CurveLP.Replay
import FormalEVM.ThreePool.Code
import FormalEVM.ThreePool.Storage
import FormalEVM.IR.Auto.Batch.ProjectInputs
import FormalEVM.IR.Auto.Batch.JournalDialogue
import FormalEVM.IR.Auto.Batch.ServiceLeaves

/-! An ordinary transfer creates a surplus. The pool pays it out, then
    exhausts its own gas while still processing the other coins. -/
namespace FormalEVM.TestJournalPaymentGas
open World World.Execution IR.Auto.Batch JournalReplay

private def coins : List Address := [401,402,403]
private def boot : Option Deployment := do
  let images := [(ThreePool.init,ThreePool.code),(Token.init,Token.code),(CurveLP.init,CurveLP.code)]
  let args := [101,401,402,403,303,100,4000000,0].flatMap (EVM.write 32)
  let creates ← ProjectReplay.materialize images ((coins.map fun a => ⟨1,101,a,[],12000000,1,[]⟩) ++
    [⟨2,101,303,[],12000000,1,[]⟩,⟨0,101,202,args,12000000,2,[]⟩])
  deploy images creates (⟨303,CurveLP.code,none⟩ :: coins.map fun a => ⟨a,Token.code,none⟩)

private def model : ProjectReplay.Model DSL.ThreePool.Pool :=
  {ctor := DSL.ThreePool.init,methods := DSL.ThreePool.methods,slots := ThreePool.storage}
private def peers (ts : List ProjectReplay.Transaction) :=
  [CurveLP.Replay.withQueries (CurveLP.Replay.model 2 ts
    "Curve.fi DAI/USDC/USDT".toUTF8.toList "3Crv".toUTF8.toList 18 0)]

private def data (sig : String) (args : List Nat := []) :=
  EVM.write 4 (EVM.methodID sig) ++ args.flatMap (EVM.write 32)
private def give := call 101 401 (data "transfer(address,uint256)" [202,7]) 100000 3 true
private def withdraw (gas : Nat) (time : Fin EVM.modulus) :=
  call 101 202 (data "withdraw_admin_fees()") gas time true
private def balance (time : Fin EVM.modulus) :=
  call 101 401 (data "balanceOf(address)" [202]) 100000 time true
private def reserves (j : State) :=
  [202,101].map fun who => j.ledger.state.current 401 (Token.balanceSlot who)

private def exercise : Except String Unit := do
  let some d := boot | throw "deployment"
  let xs := [give,withdraw 25000 4,balance 5,withdraw 30000 6,balance 7,withdraw 40000 8,
    balance 9,withdraw 40852 10,balance 11,withdraw 40853 12,balance 13]
  let some (qs,_) := play d.entry xs | throw "execution"
  let [funding,early,a,denied,b,reverted,c,late,e,success,g] := qs | throw "missing receipts"
  for (q,kinds) in [(early,[true,true]),(denied,[true,true,false]),(late,[true,true,true,true])] do
    let o := q.receipt.result
    if o.exit != .exception || o.gasLeft != 0 || o.observed.map (·.exit.success) != kinds then
      throw "parent exhaustion moved"
  if reverted.receipt.result.exit != .reverted [] ||
      reverted.receipt.result.observed.map (·.exit.success) != [true,true,true,false] ||
      success.receipt.result.exit != .returned [] || success.receipt.result.gasLeft != 0 then
    throw "revert and exact-budget success must be distinct from exhaustion"
  let [(.staticCall,first),(.call 0,.frame opening f out [] w)] := early.receipt.children
    | throw "missing transfer"
  if out.exit != .returned (EVM.write 32 1) || w.persistent.length != 2 ||
      reserves opening != [7,10^24-7] || reserves out.pending != [0,10^24] ||
      out.pending.ledger.state.logs.length != opening.ledger.state.logs.length + 1 then
    throw "missing temporary payment"
  for q in [early,denied,reverted,late] do
    let pending := q.receipt.result.pending
    if reserves pending != reserves opening || pending.ledger.state.logs != q.entry.ledger.state.logs then
      throw "payment survived failed transaction"
  for q in [a,b,c,e] do
    if q.receipt.result.exit != .returned (EVM.write 32 7) then throw "failed attempt consumed surplus"
  if g.receipt.result.exit != .returned (EVM.write 32 0) then throw "success did not pay"
  let keys := ledgerKeys [303] (coins.map fun coin => ⟨coin,101⟩)
  if !ready d.network keys d.entry xs then throw "network admission"
  if let some err := auditSamples model peers d qs then throw err
  -- The observer selects no calls. Even so, collect must audit the entire history.
  let [] ← collect model peers d qs 401 0xdeadbeef 0 | throw "unexpected observations"
  if (collect {model with methods := []} peers d qs 401 0xdeadbeef 0).toOption.isSome then
    throw "accepted unobserved call outside the DSL"
  let assets := fun ts => ServiceTrace.projectToken 1 ts :: peers ts
  let watched := (ServiceTrace.projectToken 1 (d.creates ++ qs.map Sample.tx)).observed
  if watched.length != 2 || !watched.contains (.field "balance" 101) ||
      !watched.contains (.field "balance" 202) then throw "incorrect payment footprint"
  discard <| collect model assets d qs 401 0xdeadbeef 0
  if (collect model assets d [{funding with keep := false},early] 401 0xdeadbeef 0).toOption.isSome then
    throw "accepted payment after discarded surplus"
  let (state,books) ← initializeBooks model peers d qs
  discard <| audit model 202 state books [early]
  let [view,_] := early.receipt.result.observed | throw "missing observations"
  -- Mutate both the observation and the corresponding node in the execution tree.
  let forged (frame : Frame) (exit : Exit) (gasLeft : Nat) :=
    {early with receipt.children := [(.staticCall,first),(.call 0,.frame opening frame
      {out with exit,gasLeft} [] w)],receipt.result.observed := [view,⟨.call 0,frame,exit,gasLeft⟩]}
  for (label,q) in [
      ("response",forged f (.returned (EVM.write 32 0)) out.gasLeft),
      ("calldata",forged {f with data := data "transfer(address,uint256)" [101,6]} out.exit out.gasLeft),
      ("child gas",forged f out.exit (out.gasLeft + 1)),
      ("missing transfer",{early with receipt.children := [(.staticCall,first)],receipt.result.observed := [view]}),
      ("leaked storage",{early with receipt.result.pending.ledger.state.current := out.pending.ledger.state.current}),
      ("leaked log",{early with receipt.result.pending.ledger.state.logs := out.pending.ledger.state.logs}),
      ("parent gas",{early with receipt.result.gasLeft := 1}),
      ("funded parent",{success with receipt.result.exit := .exception,receipt.result.pending := success.entry})] do
    if (audit model 202 state books [q]).toOption.isSome then throw s!"accepted forged {label}"
  if (audit {model with methods := []} 202 state books [early]).toOption.isSome then
    throw "accepted calls absent from DSL"

example : exercise.toOption.isSome = true := by native_decide

end FormalEVM.TestJournalPaymentGas
