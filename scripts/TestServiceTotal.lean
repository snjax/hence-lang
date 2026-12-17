import FormalEVM.IR.Auto.ServiceTotalHistory

namespace FormalEVM.TestServiceTotal
open World World.Execution IR.Auto.ServiceReplay

private def owner : Address := 123
-- Increment storage slot 0.
private def counter : Bytes := [0x5f, 0x54, 0x60, 1, 0x01, 0x5f, 0x55, 0]

private def intent (keep : Bool) (readonly := false) (gas := 60000) (code := counter) : Intent :=
  let external : Accounts := {current := fun _ _ => 777, original := fun _ _ => 987}
  ⟨{ledger := {state := external, code := fun _ => code}},
   ⟨owner, owner, 12, 0, [], gas, readonly⟩, keep⟩

private def state : EVM.Storage.State := {current := fun _ => 9}

-- The next input cannot overwrite the owner's slots. Other accounts and
-- the transaction's original slots still come from the new context.
#guard (submit (intent true) state).ledger.state.current owner 0 == 9
#guard (submit (intent true) state).ledger.state.current 66 0 == 777
#guard (submit (intent true) state).ledger.state.original owner 0 == 987

private def describe (q : RecordedCall) :=
  (q.before.current 0, q.atExit.current 0, q.after.current 0, q.receipt.exit)

private def attempts := [intent true, intent false, intent true true, intent true false 0, intent true]

-- Commit, discard, forbidden static write, out of gas, commit again.
#guard ((play state attempts).map fun (qs,last) => (qs.map describe,last.current 0)) == some
  ([(9,10,10,.returned []), (10,11,10,.returned []), (10,10,10,.exception),
    (10,10,10,.exception), (10,11,11,.returned [])],11)
#guard ((play state [intent true false 9000 [0x5f,0x5f,0xfd]]).map fun (qs,_) => qs.map describe) ==
  some [(9,9,9,.reverted [])]
#guard (play state []).isSome
#guard Coverage.accepts [0xfe]
#guard ((play state [intent true false 60000 (counter.dropLast ++ [0xfe])]).map
  fun (qs,_) => qs.map describe) == some [(9,9,9,.exception)]
#guard !Coverage.accepts [0x41]
#guard (play state [intent true, intent true false 123 [0x41]]).isNone

-- STATICCALL address 66 with empty input, then STOP, and discard the parent.
private def parent : Bytes := [0x5f, 0x5f, 0x5f, 0x5f, 0x60, 66, 0x5a, 0xfa, 0x00]

private def nested (child : Bytes) (gas := 60000) : Intent :=
  let i := intent false true gas
  let ledger := {i.entry.ledger with code := fun a => if a = owner then parent else child}
  {i with entry := {i.entry with ledger}}

private def observations (i : Intent) := (play state [i]).map fun (qs,_) =>
  qs.map fun (q : RecordedCall) => (q.receipt.exit, q.receipt.observed.map Observation.exit)

#guard Coverage.accepts parent
#guard observations (nested [0]) == some [(.returned [], [.returned []])]
#guard observations (nested [0x5f,0x5f,0xfd]) == some [(.returned [], [.reverted []])]
#guard observations (nested [0xfe]) == some [(.returned [], [.exception])]
-- An unsupported child matters only if execution enters it.
#guard (observations (nested [0x41])).isNone
#guard observations (nested [0x41] 0) == some [(.exception, [])]

example {allowed : Domain} {st inputs} (fit : Admissible parent owner allowed st inputs) :
    ∃ qs last, play st inputs = some (qs, last) ∧ Recorded parent owner allowed st qs last ∧
      qs.length = inputs.length := by
  obtain ⟨qs, last, ran, record⟩ := play_total (by decide +kernel : Coverage.accepts parent = true) fit
  exact ⟨qs, last, ran, record, play_length ran⟩

end FormalEVM.TestServiceTotal
