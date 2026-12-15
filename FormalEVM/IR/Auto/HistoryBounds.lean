import FormalEVM.IR.Auto.History
import FormalEVM.DSL.Fixed.Bounds

namespace FormalEVM.DSL.Fixed
theorem Flow.All.combine {α : Type} {P Q R : α → Prop} {m : Flow α}
    (left : Flow.All P m) (right : Flow.All Q m)
    (ok : ∀ x, P x → Q x → R x) : Flow.All R m := by
  induction m with
  | done x => exact ok x left right
  | call _ _ ih => exact fun r => ih r (left r) (right r)
  | _ => trivial
end FormalEVM.DSL.Fixed

namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof

theorem canonical (j : State) (f : World.Frame) : (Surface.message j f).Canonical :=
  ⟨f.sender.isLt, f.owner.isLt, j.ledger.state.timestamp.isLt⟩

/-- Derive closure for any readiness predicate equivalent to an accurate,
word-valid storage image plus its high-level invariant. Entries need not
be consecutive from a constructor and unrelated storage may be nonzero. -/
theorem Closed.ofStable {σ : Type} {ready : σ → Storage.State → Prop}
    {encode : σ → List Nat} {ds : List (Endpoint σ)} {P : σ → Prop}
    (fields : ∀ {a s}, ready a s ↔ Fits encode a s ∧ s.Valid ∧ P a)
    (size : ∀ a, (encode a).length ≤ modulus)
    (safe : DSL.Fixed.Stable P ds) (bounded : DSL.Fixed.Stable (Words encode) ds) :
    Closed ready encode ds := by
  refine ⟨fun h => (fields.mp h).1,?_,?_⟩
  · intro a s t h eq
    obtain ⟨fits,valid,init⟩ := fields.mp h
    exact fields.mpr ⟨by simpa only [Fits,eq] using fits,
      by simpa only [Storage.State.Valid,eq] using valid,init⟩
  · intro j f a t d mem h
    obtain ⟨fits,valid,init⟩ := fields.mp h
    unfold Remote.program
    refine Flow.All.combine (safe d mem a _ _ init (canonical j f))
      (bounded d mem a _ _ (fits.words valid (size a)) (canonical j f)) ?_
    exact fun r ok words applied =>
      fields.mpr ⟨applied.fits,applied.valid valid words,ok⟩

theorem Closed.ofBounds {σ : Type} {ready : σ → Storage.State → Prop}
    {encode : σ → List Nat} {ds : List (Endpoint σ)} {P : σ → Prop}
    (fields : ∀ {a s}, ready a s ↔ Fits encode a s ∧ s.Valid ∧ P a)
    (size : ∀ a, (encode a).length ≤ modulus)
    (safe : Invariant P ds) (bounded : DSL.Fixed.Stable (Words encode) ds) :
    Closed ready encode ds :=
  .ofStable fields size (fun d mem s c xs h _ => safe d mem s c xs h) bounded

end FormalEVM.IR.Auto.Coverage
