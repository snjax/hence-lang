import Hence.Core.Sound.Calls
import Hence.Core.Exec.Refuse

/-! Why a frame failed.

The guarantee describes a failed frame by its answered calls and a failure of the specification.
`Package.Reasons` says which rows of the list explain the failures of a method. Both fit together:
a call that left methods open ends in a valid state that fits the storage, and that is all the
shorter list assumes. -/
namespace Hence.Core
open EVM (Hash Bytes modulus)
open World hiding Bytes
open Spec Storage

variable {P : Package} [Hash] {asked : List Bytes}

theorem Package.At.between {x : Sound.Account} {w : Spec.Window} (wf : P.layout.WellFormed)
    (h : P.At asked x (P.waiting w)) : P.Between false w.state := by
  obtain ⟨stands,valid,_⟩ := h.waits
  refine ⟨valid.1,fun _ => ⟨⟨fun c ok => ?_,h.waits_fixed.small⟩,valid⟩⟩
  by_cases known : P.layout.Asked asked c
  · rw [← stands.read ok known]
    exact h.words _ (Storage.Layout.slot_lt wf ok)
  · rw [stands.fresh ok known]; exact Nat.two_pow_pos 256

/-- What a frame shows is a failure that the list has to explain. -/
theorem Package.Walk.canFail {me : Address} {now : Nat} {φ : Phase} {f g : Spec.Flow} {vs : List Talk}
    (wf : P.layout.WellFormed) (walk : P.Walk asked me now φ f vs g) {s : Spec.State} (good : P.Between false s)
    {gone : Nat → Prop} {why : Spec.Failure} (fails : g.Fails why ∨ g.Deserts gone why) : f.CanFailIn (P.Between false) why := by
  induction walk with
  | nil => exact fails.elim (·.canFail good) (·.canFail good)
  | skip _ _ ih => exact ih fails
  | shut s _ _ _ ih => exact .later s _ nofun (ih fails)
  | @window _ w _ _ _ _ s _ _ _ _ _ back _ ih => exact .later s _ (fun _ => back.between (w := {w with state := s}) wf) (ih fails)

/-- The rows that are left explain every failure that the guarantee admits for this method. -/
theorem Package.Refuses.explain {m : Spec.Method} {rows : List Spec.Revert} (refuses : P.Refuses false m rows)
    (wf : P.layout.WellFormed) {me : Address} {now : Nat} {φ : Phase} {s : Spec.State} {c : Spec.Ctx}
    {args : List Nat} {vs : List Talk} {g : Spec.Flow} (start : P.Begin false m s) (real : c.Real) (ticks : P.Ticks c.time)
    (walk : P.Walk asked me now φ (m.flow P.spec false s c args) vs g) {gone : Nat → Prop} {why : Spec.Failure}
    (fails : g.Fails why ∨ g.Deserts gone why) :
    ∃ r ∈ rows, ∃ pt, r.Holds P.spec false c m args pt why := by
  have good : P.Between false s := ⟨start.valid.1,fun _ => ⟨start.stored,start.valid⟩⟩
  obtain ⟨r,mem,_,_,pt,_,holds⟩ := refuses s c args why start real ticks (walk.canFail wf good fails)
  exact ⟨r,mem,pt,holds⟩

end Hence.Core
