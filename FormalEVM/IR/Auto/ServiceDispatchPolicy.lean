import FormalEVM.IR.ServiceSelector
import FormalEVM.World.Pure

namespace FormalEVM.IR.Auto.ServiceReplay
open World

variable {f : Frame}

/-- Compute the callback policy from the same roles used by Dispatch.
    Empty calldata and unknown or incomplete selectors never select a
    read-only endpoint. A valid selector needs no argument decode here. -/
def Protection.dispatch {ρ α : Type} (rows : List ρ) (describe : ρ → DSL.Service.Endpoint)
    (select : ρ → α) (fallback : α) (f : Frame) : α :=
  if 4 ≤ f.data.length then
    let hit := rows.find? fun r => decide (Region.sig (Pure.input f) = ServiceRoute.tag (describe r))
    (hit.map select).getD fallback
  else fallback

theorem Protection.matched {ρ α : Type} {rows : List ρ} {describe : ρ → DSL.Service.Endpoint}
    (select : ρ → α) (fallback : α) {r : ρ}
    (long : 4 ≤ f.data.length) (mem : r ∈ rows)
    (hit : Region.sig (Pure.input f) = ServiceRoute.tag (describe r))
    (unique : ∀ s ∈ rows, Region.sig (Pure.input f) = ServiceRoute.tag (describe s) → s = r) :
    dispatch rows describe select fallback f = select r := by
  simp only [dispatch,ite_eq_left long]
  cases found : rows.find? (fun s => decide (Region.sig (Pure.input f) = ServiceRoute.tag (describe s))) with
  | none => exact False.elim (List.find?_eq_none.mp found r mem (decide_eq_true hit))
  | some s =>
    have matched := List.find?_some found
    cases unique s (List.mem_of_find?_eq_some found) (of_decide_eq_true matched)
    rfl

end FormalEVM.IR.Auto.ServiceReplay
