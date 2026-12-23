import Hence.IR.Auto.Batch.MoveCoinTotal

namespace Hence.Tests.MoveCoinTotal
open DSL.Fixed IR.Auto.Batch Timed.Calls Timed.Calls.MoveForecast
open JournalReplay.Participants (coinKeys)

-- The read reply selects the method. Neither amount needs a participant entry.
def plan (token : World.Address) : Flow (Result (Option Unit)) :=
  let send := fun m xs => Flow.call ⟨token.val,TokenPeer.interface m,xs⟩ fun
    | .returned [_] => .done {state := some ()}
    | _ => .fail
  .call ⟨token.val,TokenPeer.interface .balanceOf,[7]⟩ fun
    | .returned [0] => send .transfer [8,0]
    | .returned [_] => send .transferFrom [7,8,2^256-1]
    | _ => .fail

example {Scope : Type} {peer : ReadPeer Scope} {mix : Mixed peer} (dom : Domain mix)
    (multi : Bool) (owner token : World.Address) {oracle : Oracle peer} (s : Snapshot mix oracle)
    (keys : mix.keys = coinKeys [owner.val,7,8]) (mem : mix.peers token)
    (other : token.val ≠ mix.asset.val) :
    ∃ p, predict dom multi owner s (plan token) = some p ∧ (result p.out).isSome = true := by
  apply predict_total
  simp only [plan,MoveForecast.Covered,MoveForecast.Admits]
  constructor
  case' right =>
    intro n _
    cases n <;> simp [MoveForecast.Admits]
  all_goals
    exact .coinOfParticipants rfl other ⟨token,rfl,mem⟩ (by simp) keys (by simp)
      (by simp [List.cons_subset,TokenPeer.interface,Token.method,Token.header,DSL.Examples.Token])

def pull (src dst value : Nat) : Request :=
  ⟨11,TokenPeer.interface .transferFrom,[src,dst,value]⟩

-- A value never populates the key set. Swapping spender and owner is observable.
example : coinCells ⟨9,by decide⟩ (pull 7 8 42) =
    [.balance 7,.balance 8,.allowance 7 9] := rfl

example : ¬ (∀ k ∈ coinCells ⟨9,by decide⟩ (pull 7 8 42),
    coinKeys [9,7] ⟨11,by decide⟩ k) := by
  intro all
  have missing := all (.balance 8) (by decide +kernel)
  simp [coinKeys,Token.tracked,IR.Auto.AddressBook.cells,IR.Auto.AddressBook.pairs] at missing

#guard (Forecast.parseSend (pull (2^160-1) 0 (2^256-1))).isSome
#guard (Forecast.parseSend (pull (2^160) 0 0)).isNone
#guard (Forecast.parseSend (pull 0 (2^160) 0)).isNone
#guard (Forecast.parseSend (pull 0 0 (2^256))).isNone
#guard (Forecast.parseSend ⟨11,TokenPeer.interface .transfer,[7]⟩).isNone

end Hence.Tests.MoveCoinTotal
