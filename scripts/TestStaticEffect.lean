import FormalEVM.IR.Auto.FrameLink

namespace FormalEVM.TestStaticEffect
open IR.Auto.FrameProof EVM

private def direct (tr : Flow) (code : Bytes) (ack := false) :=
  tr.guarded code (jumpdests code) ack 0

private def set : Flow := .next (.push 1 4) (.next .input (.next .zero (.store .done)))
private def raw : Bytes := [96,4,53,95,85,0]
#guard direct set raw
#guard !direct set [96,4,53,95,84,0]
#guard direct set ([95,95,93] ++ raw)
#guard direct set [96,1,95,93,96,4,53,95,85,95,95,93,0]

-- SSTORE, LOG and PUSH data are distinguished at actual instruction boundaries.
#guard !direct (.next (.push 1 85) .done) [96,85,0]
#guard !direct (.next (.push 1 164) .done) [96,164,0]
#guard !direct .done [0]
#guard direct .done [95,95,93,0]
#guard !direct .revert [91,95,95,253]
#guard direct .revert [95,95,93,91,95,95,253]

private def record : Flow := .next .caller (.emit [.next .zero,.mstore,
    .next (.push 1 32),.next .zero,.log 0])
private def logCode : Bytes := [51,95,82,96,32,95,160,0]
#guard direct record logCode
#guard !direct record [51,95,82,96,32,95,161,0]
#guard direct (.emit [.next .zero,.next .zero,.next .zero,.next .zero,
    .next .zero,.next .zero,.log 4]) [95,95,95,95,95,95,164,0]

-- Two input words under a namespaced KECCAK key, then the ABI true reply.
private def grant : Flow := .next .caller (.pre (.dup 1) (.next .zero (.emit [
    .mstore,.next (.push 1 4),.next .input,.next (.push 1 32),.mstore,
    .next (.push 1 64),.next .zero,.hashPair,.next (.push 1 1),.next (.push 1 161),
    .shl,.bor,.store])))
private def grantCode : Bytes := [51,128,95,82,96,4,53,96,32,82,96,64,95,32,
    96,1,96,161,27,23,85,96,1,95,82,96,32,95,243]
#guard direct grant grantCode true
#guard !direct grant grantCode false

-- A matching SSTORE on just the fall-through arm is insufficient.
private def splitPath : Flow := .next .caller (.next (.push 1 8)
  (.branch 8 (.next .zero (.next .zero (.store .done))) .revert))
private def splitCode : Bytes := [51,96,8,87,95,95,85,0,91,95,95,253]
#guard splitPath.check splitCode (jumpdests splitCode) false false 0
#guard !direct splitPath splitCode
#guard !(Flow.memory [.deny 8,.step .store]).forcesWrite
#guard (Flow.memory [.step .store,.deny 8]).forcesWrite

private def observe (code : Bytes) (gas : Nat) (ro : Bool) :=
  let j : World.Execution.State :=
    { ledger := {state := {}, code := fun _ => code},
      warm := fun _ => true, warmSlot := fun _ _ => true }
  let f : World.Frame := ⟨123,123,99,0,write 32 0,gas,ro⟩
  (World.Execution.run j f).map (fun o => (o.exit,o.gasLeft))

#guard [raw,logCode,grantCode].all fun code =>
  [0,1,4,100,100000].all fun gas =>
    observe code gas true == some (.exception,0)
#guard observe raw 10000 false == some (.returned [],9892)
#guard observe ([95,95,93] ++ raw) 10000 false == some (.returned [],9788)

end FormalEVM.TestStaticEffect
