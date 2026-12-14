import FormalEVM.Liquidity.Code
import FormalEVM.World.ExecutionOps

namespace FormalEVM.Liquidity
open World World.Execution
set_option maxRecDepth 12000

/-- Shared empty-revert tail for a process with enough free stack slots. -/
theorem revertEmpty {p : Process} {stack : List Nat} {mem : Bytes} (installed : image p = code)
    (cpu : p.cpu = ⟨58,stack,mem⟩) (small : stack.length ≤ 1022) (entry : State) :
    eval entry p =
      if p.env.gas < 5 then some ⟨entry,.exception,0,p.observations⟩
      else some ⟨entry,.reverted [],p.env.gas-5,p.observations⟩ := by
  have lead : EVM.Path (image p) (Pure.input p.env) p.cpu 5 ⟨61,0::0::stack,mem⟩ := by
    rw [installed,cpu]
    refine EVM.Path.first (g := 1) (b := ⟨59,stack,mem⟩) (by rfl) (by simp; omega) ?_
    refine EVM.Path.first (g := 2) (b := ⟨60,0::stack,mem⟩) (by rfl) (by simp; omega) ?_
    exact EVM.Path.first (g := 2) (b := ⟨61,0::0::stack,mem⟩) (by rfl) (by simp; omega) (.refl _)
  split
  · next low => exact pure_short lead low entry
  next enough =>
    let q := next p 5 ⟨61,0::0::stack,mem⟩ p.journal
    have done := halt_pure (p := q) (revert := true) (cost := 0) (data := []) (by
      rw [show image q = code from installed]
      change EVM.Action.halt 0 true (EVM.slice mem 0 0) = _
      simp [EVM.slice]) (Nat.zero_le _)
    exact Path.pure lead (Nat.le_of_not_gt enough) entry _ (halt done entry)

end FormalEVM.Liquidity
