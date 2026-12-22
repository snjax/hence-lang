import Hence.IR.Auto.ServiceForecast
import Hence.IR.Auto.SegmentForecast

/-! Combine independent sufficient conditions for a receipt. Predictors may
    overlap. Soundness rules out an unsupported result from an earlier arm
    when any later arm proves the journal step exists. -/
namespace Hence.IR.Auto
open World World.Execution ServiceReplay
namespace ServiceReplay.Series
variable {k : State} {i : Request} {p : Predictor} {r t : Option (Option Outcome)}

def Covers (k : State) (i : Request) (r : Option (Option Outcome)) : Prop :=
  r.isSome = true ∧ (driveJournal k [i]).isSome = true

theorem Covers.orElse : Covers k i (r <|> t) ↔ Covers k i r ∨ Covers k i t := by
  cases r <;> simp [Covers,or_and_left]
  exact Or.inl

theorem Covers.ofReceipt {o : Outcome} (hit : r = some (some o))
    (ran : driveJournal k [i] = some ([i.record k o],i.settle k o)) : Covers k i r :=
  ⟨by rw [hit]; rfl,by rw [ran]; rfl⟩

theorem Sound.covers (h : Sound k p) (hit : (p i).isSome = true) (defined : p i ≠ some none) :
    Covers k i (p i) := by
  obtain ⟨r,got⟩ := Option.isSome_iff_exists.mp hit
  cases r with
  | none => contradiction
  | some o => exact Covers.ofReceipt got (h i _ got)

theorem Sound.definite (h : Sound k p) (ok : Covers k i (p i)) :
    ∃ o, p i = some (some o) ∧ driveJournal k [i] = some ([i.record k o],i.settle k o) := by
  obtain ⟨hit,done⟩ := ok
  obtain ⟨r,got⟩ := Option.isSome_iff_exists.mp hit
  have ran := h i _ got
  cases r with
  | none => rw [ran] at done; contradiction
  | some o => exact ⟨o,got,ran⟩

theorem denied_defined {plan : Bucket.Plan} {owner : Address} : denied plan owner k i ≠ some none := by
  unfold denied
  dsimp only
  repeat' first | split | simp
end ServiceReplay.Series

theorem Segment.gated_defined {c : EVM.Bytes} {body : Segment.Body c} {j : State} {f : Frame} :
    Segment.gated body j f ≠ some none := by
  intro bad
  unfold Segment.gated at bad
  split at bad
  · split at bad
    · cases bad
    obtain ⟨b,_,hit⟩ := Option.map_eq_some_iff.mp bad
    have valid := b.supported
    unfold observe at hit
    cases eq : b.out.1 <;> simp [eq,Pure.observed] at valid hit
  · cases bad
end Hence.IR.Auto
