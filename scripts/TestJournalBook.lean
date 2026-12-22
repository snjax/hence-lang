import Hence.IR.Auto.Batch.JournalBook

namespace Hence.TestJournalBook
open World World.Execution IR.Auto IR.Auto.Batch ServiceReplay JournalReplay

-- Forward the supplied calldata to the LP, then revert. A history built
-- only from committed logs would miss both the pair and the proxy sender.
private def forward : Bytes :=
  [0x36,0x5f,0x5f,0x37,0x5f,0x5f,0x36,0x5f,0x5f,0x60,100,0x5a,0xf1,0x50,0x5f,0x5f,0xfd]
private def world : State :=
  {ledger := {state := {}, code := fun a => if a = 101 then forward else [0]}}
private def approve (owner : Address) (spender : Nat) (keep := true) : Request :=
  {frame := ⟨owner,owner,60,0,EVM.write 4 0x095ea7b3 ++ EVM.write 32 spender ++ EVM.write 32 1,
    200000,false⟩, keep, opening := some {}}
private def books : List ProjectReplay.Book := [⟨103,60⟩]
private def result (who : List Nat) (xs : List Request) :=
  (driveJournal world xs).map fun (qs,_) =>
    (Participants.tested 100 books qs, Participants.inBook who 100 books qs,
      Leaf.Ledger.collect 100 (visits qs))

#guard Participants.ready [0,60,101] books
#guard !Participants.ready [0,101] books
#guard result [60,150] [approve 100 150] == some (true,true,[(60,150)])
#guard result [60,150] [approve 100 60] == some (true,true,[(60,60)])
#guard result [60] [approve 100 150 false] == some (true,false,[(60,150)])
#guard result [60] [approve 100 (2^160 + 150)] == some (true,true,[])
#guard result [60] [approve 103 150 false] == some (true,false,[])
#guard result [60,150] [approve 103 150] == some (true,true,[])
#guard result [60,150] [approve 101 150] == some (true,false,[(101,150)])
#guard result [60,101,150] [approve 101 150] == some (true,true,[(101,150)])

end Hence.TestJournalBook
