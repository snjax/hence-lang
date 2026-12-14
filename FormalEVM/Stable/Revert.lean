import FormalEVM.Stable.Code
import FormalEVM.V1.CheckedCall
import FormalEVM.World.ExecutionOps

namespace FormalEVM.Stable
open World World.Execution
set_option maxRecDepth 12000

/-- Shared empty-revert tail for a process with enough free stack slots. -/
theorem revertEmpty {p : Process} {stack : List Nat} {mem : Bytes} (installed : image p = code)
    (cpu : p.cpu = ⟨54,stack,mem⟩) (small : stack.length ≤ 1022) (entry : State) :
    eval entry p =
      if p.env.gas < 5 then some ⟨entry,.exception,0,p.observations⟩
      else some ⟨entry,.reverted [],p.env.gas-5,p.observations⟩ := by
  have lead : EVM.Path (image p) (Pure.input p.env) p.cpu 5 ⟨57,0::0::stack,mem⟩ := by
    rw [installed,cpu]
    refine EVM.Path.first (g := 1) (b := ⟨55,stack,mem⟩) (by rfl) (by simp; omega) ?_
    refine EVM.Path.first (g := 2) (b := ⟨56,0::stack,mem⟩) (by rfl) (by simp; omega) ?_
    exact EVM.Path.first (g := 2) (b := ⟨57,0::0::stack,mem⟩) (by rfl) (by simp; omega) (.refl _)
  split
  · next low => exact pure_short lead low entry
  next enough =>
    let q := next p 5 ⟨57,0::0::stack,mem⟩ p.journal
    have done := halt_pure (p := q) (revert := true) (cost := 0) (data := []) (by
      rw [show image q = code from installed]
      change EVM.Action.halt 0 true (EVM.slice mem 0 0) = _
      simp [EVM.slice]) (Nat.zero_le _)
    exact Path.pure lead (Nat.le_of_not_gt enough) entry _ (halt done entry)

theorem rejectTail {p : Process} (installed : image p = code)
    (pc : p.cpu.pc = 54) (bound : p.cpu.stack.length ≤ 1022) : V1.Abort p := by
  have done := revertEmpty installed
    (show p.cpu = ⟨54,p.cpu.stack,p.cpu.memory⟩ by rw [←pc]) bound
  by_cases low : p.env.gas < 5
  · exact .exception (fun entry => by rw [done,ite_eq_left low])
  · exact ⟨.reverted [],p.env.gas-5,p.observations,.inr rfl,
      fun entry => by rw [done,ite_eq_right low]⟩

end FormalEVM.Stable
