import Hence.Core.Exec.Check
import Hence.Core.Exec.Frames

/-! The computed check of a contract that calls others. -/
namespace Hence.Core
open Exec

/-- The code is explored with its lock, and every path treats the lock well. -/
def Package.checkCalls (P : Package) (fuel : Nat) (parts : List Part) : Bool :=
  P.covers P.code fuel parts && P.windows.isEmpty && parts.all (·.all fun (l,_) => l.locked P.guard)

theorem Package.checkCalls_sound {P : Package} {fuel : Nat} {parts : List Part}
    (ok : P.checkCalls fuel parts = true)
    (all : ∀ x ∈ (ways P.spec).zip parts, ∀ y ∈ x.2, Condition P x.1 y.1 y.2) : P.Checked := by
  simp only [checkCalls,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at ok
  obtain ⟨⟨ok,single⟩,locks⟩ := ok
  refine ⟨single,fun w mem => ?_⟩
  obtain ⟨part,my,run,bound,fine⟩ := covers_sound ok all w mem
  refine ⟨fuel,_,run,bound,fun l m => ?_,fine⟩
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  exact locks part my x mx

end Hence.Core
