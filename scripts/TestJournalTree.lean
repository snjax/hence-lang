import FormalEVM.IR.Auto.JournalTree

namespace FormalEVM.TestJournalTree
open World World.Execution IR.Auto.ServiceReplay IR.Auto.Batch

-- The policy can be chosen after execution, using the whole receipt list.
example {xs : List Request} {qs : List RecordedCall} {j k : State}
    {trees : List JournalTree.Validator} (policy : List RecordedCall → FrameReplay.EntryCheck)
    (ran : JournalTree.collect j xs = some (qs,k,trees))
    (ok : trees.all (· (policy qs)) = true) :
    driveJournal j xs = some (qs,k) ∧
    qs.all (fun q => FrameReplay.validates (policy qs) q.entry q.frame) = true :=
  ⟨(JournalTree.sound ran).1,((JournalTree.sound ran).2 (policy qs)).symm.trans ok⟩

private def invoke (a : UInt8) : Bytes :=
  [0x5f,0x5f,0x5f,0x5f,0x5f,0x60,a,0x5a,0xf1,0x50]
private def code (a : Address) : Bytes :=
  if a = 100 then [0x5f,0x54,0x60,1,0x01,0x5f,0x55,0] else
  if a = 101 then invoke 100 ++ invoke 100 ++ [0] else
  if a = 102 then invoke 101 ++ [0x5f,0x5f,0xfd] else
  if a = 103 then invoke 1 ++ [0] else []
private def world : State := {ledger := {state := {},code}}
private def call (owner : Address) (keep := true) : Request :=
  {frame := ⟨owner,owner,300,0,[],200000,false⟩, keep, opening := some {}}
private def below (upper : Nat) : FrameReplay.EntryCheck :=
  fun j f => f.owner != 100 || j.ledger.state.current 100 0 < upper
private def probe (xs : List Request) :=
  (JournalTree.collect world xs).map fun (qs,k,trees) =>
    (qs.length,k.ledger.state.current 100 0,
      trees.map (fun (v : JournalTree.Validator) => v (below 1)),
      trees.map (fun (v : JournalTree.Validator) => v (below 2)),
      trees.all (· (below 4)))

-- The deep call reverts and the next root is discarded. Both must keep
-- their child inputs. Each second sibling sees the increment by the first.
#guard probe [call 102,call 101 false,call 101,call 101,call 100] ==
  some (5,5,[false,false,false,false,true],[true,true,true,false,true],true)
#guard probe [] == some (0,0,[],[],true)
-- A native child or an unfunded later request rejects the whole journal.
#guard probe [call 101,call 103] == none
#guard probe [call 101,{call 100 with fee := some 1}] == none

end FormalEVM.TestJournalTree
