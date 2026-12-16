import FormalEVM.IR.Auto.ServicePreflight

namespace FormalEVM.TestServiceJournal
open World World.Execution IR.Auto.ServiceReplay

private def owner : Address := 123
private def sender : Address := 99
-- Increment slot 0 and mark the transient slot in the same frame.
private def counter : Bytes := [0x5f,0x54,0x60,1,0x01,0x5f,0x55,0x60,1,0x5f,0x5d,0]
private def world (code := counter) : State :=
  {ledger := {state := {}, code := fun a => if a = owner then code else [],
              balance := fun a => if a = sender then 20 else 0}}

private def call (value : Nat) (keep := true) (gas := 50000) (fresh := false) : Request :=
  {frame := ⟨owner,owner,sender,value,[],gas,false⟩, keep,
   opening := if fresh then some {timestamp := 128} else none}

private def observe (q : RecordedCall) :=
  let s := q.entry.ledger.state
  (q.entry.ledger.balance sender,q.entry.ledger.balance owner,s.current owner 0,
   s.original owner 0,s.transient owner 0,s.timestamp.val,q.receipt.exit)

private def playback (xs : List Request) (code := counter) :=
  (driveJournal (world code) xs).map fun (qs,j) =>
    (qs.map observe,j.ledger.balance sender,j.ledger.balance owner,j.ledger.state.current owner 0)

-- Old effects are carried through both forms of rollback. Opening a new
-- transaction resets the transient slot and snapshots actual storage.
#guard playback [call 2,call 3 false,call 4 true 0,call 6 true 50000 true] == some
  ([(18,2,0,0,0,0,.returned []),(15,5,1,0,1,0,.returned []),
    (14,6,1,0,1,0,.exception),(12,8,1,1,0,128,.returned [])],12,8,2)
#guard playback [call 2,call 20] == none
#guard playback [call 3,call 7] [0x5f,0x5f,0xfd] == some
  ([(17,3,0,0,0,0,.reverted []),(13,7,0,0,0,0,.reverted [])],20,0,0)
#guard playback [{call 3 with frame := {(call 3).frame with readOnly := true}}] == none
-- A zero-value sibling after a committed child sees the child's state.
private def nested : Bytes := [0x5f,0x5f,0x5f,0x5f,0x60,1,0x60,77,0x5a,0xf1,0x00]
private def linked : State :=
  let s := world nested
  {s with ledger := {s.ledger with code := fun a => if a = 77 then counter else s.ledger.code a}}
#guard ((driveJournal linked [call 5 true 120000,call 0 false 120000]).map fun (qs,j) =>
  (qs.map (fun q => q.entry.ledger.state.current 77 0), j.ledger.state.current 77 0,
    j.ledger.balance 77,j.ledger.balance owner)) == some ([0,1],1,1,4)

private def test (j : State) (xs : List Request) (fuel := 128) (admit : FrameTest := fun _ _ => true) :=
  preflight owner fuel admit (fun _ _ => false) j xs

-- Earlier calls need real results for the following balance and slot tests.
-- The last call is local and requires no VM steps.
#guard test (world counter) [call 20] 0
#guard !test (world counter) [call 20,call 0] 0
#guard !test (world counter) [call 1,call 20]
#guard test (world counter) [call 1 false,call 20]
#guard test (world counter) [call 1 true 0,call 20]
#guard test (world [0x5f,0x5f,0xfd]) [call 1,call 20]
#guard !test (world [0x41]) [call 1,call 1]
#guard !test (world counter) [{call 1 with frame := {(call 1).frame with owner := 78}}]
#guard !test (world counter) [{call 1 with frame := {(call 1).frame with codeAt := 78}}]
#guard !test (world counter) [{call 1 with frame := {(call 1).frame with readOnly := true}}]
private def counted : FrameTest := fun j f =>
  j.ledger.state.current 77 0 == (if f.value == 0 then 1 else 0)
#guard test linked [call 5 true 120000,call 0 false 120000] 128 counted
#guard !test linked [call 5 false 120000,call 0 false 120000] 128 counted

example {allowed : Domain} {inputs : List Request} (fit : ReadyJournal owner allowed (world counter) inputs) :
    ∃ qs k, driveJournal (world counter) inputs = some (qs,k) ∧ qs.length = inputs.length := by
  obtain ⟨qs,k,_,ran,order,_⟩ := driveJournal_total (st := {}) (by decide +kernel :
    Coverage.accepts counter = true) rfl rfl (by decide +kernel) fit
  exact ⟨qs,k,ran,by simpa only [List.length_map] using congrArg List.length order⟩
end FormalEVM.TestServiceJournal
