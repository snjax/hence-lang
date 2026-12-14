import FormalEVM.Liquidity.Code
import FormalEVM.Proof.Constant
import FormalEVM.Proof.Deployment
import FormalEVM.DSL.Examples.LiquidityLP

namespace FormalEVM.Liquidity
open EVM
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

theorem creation (i : Input) (gas : Nat) :
    run init i gas = (Proof.boot code 298 i).settle gas := by
  have first : Path init i {} 5 ⟨3,[14,i.value],[]⟩ := by
    refine Path.first (g := 2) (b := ⟨1,[i.value],[]⟩) (by rfl) (by simp) ?_
    exact Path.first (g := 3) (b := ⟨3,[14,i.value],[]⟩) (by rfl) (by simp) (.refl _)
  have edge : step init i ⟨3,[14,i.value],[]⟩ =
      if i.value = 0 then .next 10 ⟨4,[],[]⟩ else .next 10 ⟨14,[],[]⟩ := by
    have dest : 14 ∈ jumpdests init := by decide +kernel
    change (if i.value = 0 then Action.next 10 ⟨4,[],[]⟩ else
      if 14 ∈ jumpdests init then Action.next 10 ⟨14,[],[]⟩ else .exception) = _
    rw [ite_eq_left dest]
  apply Returns.run
  unfold Proof.boot
  split
  next h =>
    rw [ite_eq_left h] at edge
    have tail : Returns init i ⟨4,[],[]⟩ ⟨283,false,code⟩ :=
      constant_returns (n := 7) (by decide +kernel) i
    exact (first.trans (.cons edge (by simp) (.refl _))).returns tail
  next h =>
    rw [ite_eq_right h] at edge
    have tail : Returns init i ⟨14,[],[]⟩ ⟨5,true,[]⟩ :=
      constant_returns (n := 4) (by decide +kernel) i
    exact (first.trans (.cons edge (by simp) (.refl _))).returns tail

theorem deployment : Proof.Deployment.Price DSL.Examples.Liquidity init code 75618 356316 := by
  refine Proof.Deployment.ofBoot ?_ creation (by decide +kernel)
  intro sender addr out s
  have exec : DSL.Examples.Liquidity.initializer.execute {sender := sender} [] =
      some {result := .success 0} := rfl
  change _ ↔ out = ({result := .success 0} : DSL.Outcome) ∧ s = DSL.empty
  simp [DSL.Contract.initializes,DSL.Examples.Liquidity.checked,addr,exec,DSL.Plan.realizes]
  intro _
  constructor
  · rintro ⟨eq,_⟩
    exact funext fun k => eq.frame (by simp)
  · rintro rfl
    exact ⟨by intro k; simp [DSL.equation,DSL.Equation.holds],
      DSL.Examples.Liquidity.Valid.initial.invariant⟩

end FormalEVM.Liquidity
