import FormalEVM.IR.Auto.Batch.JournalProbe
import FormalEVM.IR.Auto.Batch.ProjectInputs
import FormalEVM.CurveLP.Bootstrap

/-! A writer can change its STATICCALL target through a preceding request.
    Reachability depends on settlement and gas, not just the new address. -/
namespace FormalEVM.TestJournalProbe
open World World.Execution IR.Auto IR.Auto.Batch ServiceReplay JournalReplay

private def renameID := EVM.methodID "set_name(string,string)"
private def rename := EVM.write 4 renameID ++ EVM.write 32 64 ++ EVM.write 32 96 ++
  EVM.write 32 0 ++ EVM.write 32 0
private def change := EVM.write 4 (EVM.methodID "set_minter(address)") ++ EVM.write 32 1
private def req (data : EVM.Bytes) (keep := true) (gas := 500000) :=
  call 101 303 data gas 1 keep

private def test : Except String Unit := do
  let .created code post gas := Creation.run CurveLP.init ⟨0,101,303,0,12000000,[]⟩
    | throw "LP creation failed"
  let t : ProjectReplay.Transaction :=
    ⟨some 2,101,303,[],12000000,gas,0,.returned code,post.logs,[],[],[]⟩
  let j := Creation.activate 303 code post {state := {}} {}
  let a : Deployment := ⟨j,[⟨303,CurveLP.init,code,12000000,gas,post,[]⟩],[t],t⟩
  let writer := req rename
  let setup := req change
  let malformed := req (EVM.write 4 renameID)
  let empty := req []
  let poor := req rename true 0
  let bad := [empty,setup,poor,malformed,writer,empty]
  if !direct a bad || complete a bad then throw "unmodeled STATICCALL admitted"
  if obstruction a bad 303 0 != some (4,303,renameID,1) then throw "wrong index or issuer"
  if !complete a (bad.take 4) then throw "earlier OOG or malformed input misclassified"
  let discard := [req change false,writer,empty,malformed]
  if !complete a discard || (obstruction a discard 303 0).isSome then
    throw "discarded transaction changed the issuer"
  let some (qs,_) := driveJournal j discard | throw "missing journal"
  if !qs.any (fun q => q.receipt.observed.any fun child => child.frame.codeAt == 101) then
    throw "expected to reach the ordinary issuer"
  if complete a [call 101 404 [] 1000 1 true] ||
      direct a [{writer with frame := {writer.frame with codeAt := 404}}] ||
      complete a [{writer with frame := {writer.frame with value := 1}}] ||
      complete a [{writer with fee := some 1}] ||
      !complete a [{writer with fee := some 0}] then throw "invalid root envelope"
  let some paid := Request.funded 101 303 rename.length rename 500000 3 1 | throw "invalid funded call"
  let budget := paid.limit * 3 + rename.length
  let funded := {a with entry := {j with ledger := {j.ledger with
    balance := fun addr => if addr == 101 then budget else 0}}}
  let some ([sample],last) := play funded.entry [paid] | throw "funded call missing"
  if !rejectsValue sample || last.ledger.balance 303 != 0 ||
      last.ledger.balance 101 != budget - 3 * sample.tx.used ||
      complete funded [paid,paid] then throw "failed value transfer or gas debit"
  if rejectsValue {sample with receipt := {sample.receipt with
      result := {sample.receipt.result with exit := .returned []}}} then throw "accepted payment"
  let altered := {t with initialFunds := [(101, budget)]}
  if (ProjectReplay.openingLedger [t,altered]).ledger.balance 101 != 0 ||
      (ProjectReplay.openingLedger [altered,t]).ledger.balance 101 != budget then
    throw "balance supplied after deployment"
  let one := {t with limit := 1000, used := 80}
  let two := {one with sender := 103, used := 100}
  let three := {one with used := 1000}
  let start : ProjectReplay.Funds := [(101,2240), (103,100)]
  let prices := [some 3, none, some 2]
  let creates := [one,two,three]
  let .ok settled := ProjectReplay.settleCreates start prices [{one with limit := 700},two,three]
    | throw "did not return unused gas"
  if settled != [(101,0),(103,100)] then throw "wrong sender or residual funds"
  let funded := ProjectReplay.withFunds settled [{one with limit := 700},two,three]
  let after := ProjectReplay.openingLedger funded
  if after.ledger.nonce 101 == 0 || !ProjectReplay.creationPaid start prices funded after ||
      ProjectReplay.creationPaid start prices funded (ProjectReplay.openingLedger creates) then
    throw "inconsistent funding accepted or empty sender lost"
  if (ProjectReplay.settleCreates start prices creates).toOption.isSome ||
      (ProjectReplay.settleCreates start [some 3] creates).toOption.isSome ||
      (ProjectReplay.settleCreates start [some 0] [{one with used := 1001}]).toOption.isSome ||
      (ProjectReplay.settleCreates start [some 0] [{one with sender := 1}]).toOption.isSome then
    throw "invalid deployment admitted"

example : test.toOption.isSome = true := by native_decide
end FormalEVM.TestJournalProbe
