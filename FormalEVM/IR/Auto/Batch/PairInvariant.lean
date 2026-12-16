import FormalEVM.IR.Auto.Batch.Invariant

/-! Source-level frame and width conditions for a binary table. As with
    other Fixed stability proofs, every external reply is quantified. -/
namespace FormalEVM.IR.Auto.Batch.PairInvariant
open DSL.Fixed

/-- The selected endpoints preserve the whole table on every success,
    including entries not mentioned by their ABI. -/
def Preserves {σ : Type} (limits : σ → Nat → Nat → Nat) (ds : List (Endpoint σ)) : Prop :=
  ∀ prev, Stable (fun a => limits a = prev) ds

macro "verify_pair_unchanged " limits:ident : tactic =>
  `(tactic| (
    intro prev
    verify_state_invariant $limits:ident finish assumption))

macro "verify_pair_bounds " limits:ident : tactic =>
  `(tactic| verify_state_invariant $limits:ident finish (grind only))

end FormalEVM.IR.Auto.Batch.PairInvariant
