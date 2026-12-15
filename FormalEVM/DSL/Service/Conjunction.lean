import FormalEVM.DSL.Service.Core

/-! The initial checks of a straight-line service body commute when they
    cannot change the frame and all fail with the same empty error. -/
namespace FormalEVM.DSL.Service.Conjunction

def plain : Action → Bool
  | .rule ⟨[], .check _⟩ none | .rule ⟨[], .require _ none⟩ none => true
  | _ => false

/-- Compare the sets of initial checks, retaining the exact suffix and
    outputs. A guarded action or a typed failure also ends the prefix. -/
def agrees : Option Body → Body → Bool
  | some (.finish xs ys), .finish us vs =>
    let a := xs.takeWhile plain
    let b := us.takeWhile plain
    decide (a ⊆ b ∧ b ⊆ a ∧ xs.dropWhile plain = us.dropWhile plain ∧ ys = vs)
  | _, _ => false

end FormalEVM.DSL.Service.Conjunction
