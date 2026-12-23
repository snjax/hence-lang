import Hence.IR.Auto.Batch.MoveTotal

namespace TestMoveTotal
open Hence IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed.Calls DSL.Fixed
open MoveForecast

private def query : Request := ⟨27,TokenPeer.interface .balanceOf,[80]⟩
private def send : Request := ⟨27,TokenPeer.interface .transfer,[80,7]⟩

-- Read, write, and read on the updated book. Only an acknowledgement
-- of 1 can resume a successful write.
private def exchange : Flow (Result Nat) :=
  .call query fun
    | .returned [x] => .call send fun
      | .returned [1] => .call query fun
        | .returned [y] => .done ⟨y,[x,y],[]⟩
        | _ => .fail
      | .reverted => .fail
      | _ => .call query fun _ => .done ⟨x,[],[]⟩
    | _ => .fail

variable {Scope : Type} {peer : ReadPeer Scope} {mix : Mixed peer} {oracle : Oracle peer}

example (dom : Domain mix) (multi : Bool) (owner : World.Address) (s : Snapshot mix oracle)
    (other : 27 ≠ mix.asset.val) (mem : mix.peers 27)
    (readKeys : ∀ k ∈ readCells query, mix.keys 27 k)
    (sendKeys : ∀ k ∈ touched owner send, mix.keys 27 k) :
    ∃ p, predict dom multi owner s (checked exchange) = some p ∧ (result p.out).isSome = true := by
  have read : Available dom multi owner oracle query :=
    .query rfl other 27 rfl mem rfl (by decide +kernel) readKeys (fun _ => rfl)
  have move : Available dom multi owner oracle send :=
    .send rfl other 27 rfl mem rfl sendKeys (by decide +kernel)
  apply predict_total
  refine ⟨read,fun x _ => ⟨move,fun n ack => ?_⟩⟩
  have one : n = 1 := ack.resolve_left (by decide +kernel)
  subst n
  exact ⟨read,fun _ _ => rfl⟩

-- An unsupported handler must not become a successful forecast.
example (ok : Request → Prop) :
    ¬ Covered ok (checked (.call query fun _ => .done ⟨0,[],[]⟩ : Flow (Result Nat))) := by
  intro h
  contradiction

-- A view can return zero. Restricting its continuation to 1 would
-- bypass the unsupported handler in the zero branch.
example (ok : Request → Prop) :
    ¬ Covered ok (checked (.call query fun
      | .returned [0] => .call send fun _ => .done ⟨0,[],[]⟩
      | _ => .fail : Flow (Result Nat))) := by
  intro h
  obtain ⟨_,next⟩ := h
  have bad := next 0 (.inl rfl)
  contradiction

#print axioms Hence.IR.Auto.Batch.Timed.Calls.MoveForecast.predict_total
end TestMoveTotal
