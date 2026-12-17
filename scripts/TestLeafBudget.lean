import FormalEVM.CurveLP.Catalog
import FormalEVM.CurveLP.Replay
import FormalEVM.IR.Auto.Batch.JournalPartition

/-! One-gas LP call, followed by retries. No receipt may manufacture a gas
failure. The general checker also covers writes before an exceptional halt. -/
namespace FormalEVM.TestLeafBudget
open World World.Execution IR.Auto.Batch

private def caller : Address := 0xabcdef
private def lp : Address := 0x1003
private def request (gas : Nat) :=
  JournalReplay.call caller lp (EVM.write 4 (EVM.methodID "totalSupply()")) gas 1710000005 true

private def exercise : Except String Unit := do
  let .created code post gas := Creation.run CurveLP.init ⟨0,caller,lp,0,12000000,[]⟩
    | throw "LP creation failed"
  let t : ProjectReplay.Transaction :=
    ⟨some 3,caller,lp,[],12000000,gas,1710000003,.returned code,post.logs,[],[],[]⟩
  let j := Creation.activate lp code post {state := {}} {}
  let model := CurveLP.Replay.withQueries (CurveLP.Replay.model 3 []
    "Curve.fi DAI/USDC/USDT".toUTF8.toList "3Crv".toUTF8.toList 18 0)
  let books ← LeafReplay.inspect [model] t j none []
  let client : ProjectReplay.Model Nat :=
    {ctor := ⟨[],fun _ _ => pure 111⟩, methods := [], slots := fun _ => []}
  let xs := [request 1,request 500,request 100000]
  let some ([low,mid,ok],_) := JournalReplay.play j xs | throw "execution unavailable"
  if low.tx.used != 21065 || low.tx.result != .exception || mid.tx.result != .exception ||
      ok.tx.result != .returned (EVM.write 32 0) then throw "wrong gas or output"
  let _ ← JournalReplay.audit client 0x1004 111 books [low,mid,ok]
  let f := low.frame
  let o := low.receipt.result
  let j := low.entry
  if !LeafBudget.check j f {} || !LeafBudget.check mid.entry mid.frame {} ||
      LeafBudget.check ok.entry ok.frame {} then throw "wrong budget classification"
  let some i := books.lookup lp | throw "missing book"
  if (LeafReplay.invoke i f .exception []).toOption.isSome then throw "unproved exception"
  let forged := fun g receipt writes =>
    (LeafReplay.visit 4 books (.frame j g receipt [] writes)).toOption.isSome
  let bad := {j.ledger.state with logs := [⟨lp.val,[],[]⟩]}
  if forged ok.frame o {} || forged f {o with gasLeft := 1} {} ||
      forged f {o with exit := .reverted []} {} ||
      forged f {o with pending := {j with ledger := {j.ledger with state := bad}}} {} ||
      forged f {o with observed := [⟨.staticCall,f,.exception,0⟩]} {} ||
      forged f o {persistent := [1]} || forged f o {transient := [1]} then
    throw "forged gas exception"
  for data in [[0xde,0xad,0xbe,0xef], EVM.write 4 (EVM.methodID "transfer(address,uint256)")] do
    let short := {f with data}
    if !forged short o {} || forged {short with gas := 100000} o {} ||
        (LeafReplay.invoke i short .exception []).toOption.isSome then
      throw "ABI miss requires a genuine gas shortage"
  let invalid := {j with ledger := {j.ledger with code := fun _ => [0x50]}}
  if (LeafReplay.visit 4 books (.frame invalid f {o with pending := invalid} [] {})).toOption.isSome then
    throw "stack underflow presented as gas exception"

example : exercise.toOption.isSome = true := by native_decide

private def accepts (code : Bytes) (gas : Nat) (w : FrameReplay.Writes := {}) (ro := false) :=
  LeafBudget.check {ledger := {state := {},code := fun _ => code}}
    {(request gas).frame with readOnly := ro} w

-- Failures independent of gas, clean reverts and success with exactly zero left.
#guard !accepts [0x50] 0
#guard !accepts [0xfe] 1
#guard !accepts [0x5f,0x5f,0x5d] 4 {} true
#guard !accepts [0x5f,0x5f,0xfd] 4
#guard !accepts [0x5f,0x00] 2
#guard accepts [0x5f,0x00] 1
-- A completed TSTORE followed by exhaustion rolls back. The tracked key
-- must be exactly that of the completed instruction, never the failing one.
#guard accepts [0x5f,0x5f,0x5d,0x5f] 104 {transient := [0]}
#guard !accepts [0x5f,0x5f,0x5d,0x5f] 104 {}
#guard accepts [0x5f,0x5f,0x5d,0x5f] 103 {}

end FormalEVM.TestLeafBudget
