import FormalEVM.DSL.Service.Core

/-! Adjacent checks of a straight-line service body commute when they
    cannot change the frame and all fail with the same empty error. -/
namespace FormalEVM.DSL.Service.Conjunction

def plain : Action → Bool
  | .rule ⟨[], .check _⟩ none | .rule ⟨[], .require _ none⟩ none => true
  | _ => false

/-- Compare independent checks by set membership. Each other action
    must match exactly, and starts a fresh run. One step consumes at
    least one action from the left or terminates on the final run. -/
def sameRuns : Nat → List Action → List Action → Bool
  | 0, _, _ => false
  | fuel+1, xs, ys =>
    let a := xs.takeWhile plain
    let b := ys.takeWhile plain
    decide (a ⊆ b ∧ b ⊆ a) &&
      match xs.dropWhile plain, ys.dropWhile plain with
      | [], [] => true
      | x::xt, y::yt => decide (x = y) && sameRuns fuel xt yt
      | _, _ => false

def sameBlock (xs ys : List Action) : Bool := sameRuns (xs.length + 1) xs ys

def agrees : Option Body → Body → Bool
  | some (.finish xs ys), .finish us vs => sameBlock xs us && decide (ys = vs)
  | _, _ => false

end FormalEVM.DSL.Service.Conjunction
