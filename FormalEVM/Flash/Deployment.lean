import FormalEVM.Proof.Deployment
import FormalEVM.Proof.Constant
import FormalEVM.Flash.ClientSpec
import FormalEVM.Flash.ClientCode
import FormalEVM.Flash.Code

namespace FormalEVM.Flash
open EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

theorem creation (i : Input) (gas : Nat) :
    run init i gas = (Proof.boot code 121 i).settle gas := by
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
    have tail : Returns init i ⟨4,[],[]⟩ ⟨106,false,code⟩ :=
      constant_returns (n := 7) (by decide +kernel) i
    exact (first.trans (.cons edge (by simp) (.refl _))).returns tail
  next h =>
    rw [ite_eq_right h] at edge
    have tail : Returns init i ⟨14,[],[]⟩ ⟨5,true,[]⟩ :=
      constant_returns (n := 4) (by decide +kernel) i
    exact (first.trans (.cons edge (by simp) (.refl _))).returns tail

theorem deployment : Proof.Deployment.Price DSL.Examples.Flash init code 60952 157073 := by
  refine Proof.Deployment.ofBoot ?_ creation (by decide +kernel)
  intro sender addr out s
  have exec : DSL.Examples.Flash.initializer.execute {sender := sender} [] =
      some {result := .success 0} := rfl
  have inv := DSL.Contract.stateless_invariant (contract := DSL.Examples.Flash) rfl rfl
  have checked : DSL.Examples.Flash.valid = true := by decide +kernel
  change _ ↔ out = ({result := .success 0} : DSL.Outcome) ∧ s = DSL.empty
  simp [DSL.Contract.initializes,checked,addr,exec,DSL.Plan.realizes,DSL.Equations.nil_iff,inv]

namespace Client

theorem creation (i : Input) (gas : Nat) :
    run init i gas = (Proof.boot code 55 i).settle gas := by
  have first : Path init i {} 5 ⟨3,[13,i.value],[]⟩ := by
    refine Path.first (g := 2) (b := ⟨1,[i.value],[]⟩) (by rfl) (by simp) ?_
    exact Path.first (g := 3) (b := ⟨3,[13,i.value],[]⟩) (by rfl) (by simp) (.refl _)
  have edge : step init i ⟨3,[13,i.value],[]⟩ =
      if i.value = 0 then .next 10 ⟨4,[],[]⟩ else .next 10 ⟨13,[],[]⟩ := by
    have dest : 13 ∈ jumpdests init := by decide +kernel
    change (if i.value = 0 then Action.next 10 ⟨4,[],[]⟩ else
      if 13 ∈ jumpdests init then Action.next 10 ⟨13,[],[]⟩ else .exception) = _
    rw [ite_eq_left dest]
  apply Returns.run
  unfold Proof.boot
  split
  next h =>
    rw [ite_eq_left h] at edge
    have tail : Returns init i ⟨4,[],[]⟩ ⟨40,false,code⟩ :=
      constant_returns (n := 7) (by decide +kernel) i
    exact (first.trans (.cons edge (by simp) (.refl _))).returns tail
  next h =>
    rw [ite_eq_right h] at edge
    have tail : Returns init i ⟨13,[],[]⟩ ⟨5,true,[]⟩ :=
      constant_returns (n := 4) (by decide +kernel) i
    exact (first.trans (.cons edge (by simp) (.refl _))).returns tail

theorem deployment : Proof.Deployment.Price DSL.Examples.FlashClient init code 55186 79641 := by
  refine Proof.Deployment.ofBoot ?_ creation (by decide +kernel)
  intro sender addr out s
  have exec : DSL.Examples.FlashClient.initializer.execute {sender := sender} [] =
      some {result := .success 0} := rfl
  have inv := DSL.Contract.stateless_invariant (contract := DSL.Examples.FlashClient) rfl rfl
  have checked : DSL.Examples.FlashClient.valid = true := by decide +kernel
  change _ ↔ out = ({result := .success 0} : DSL.Outcome) ∧ s = DSL.empty
  simp [DSL.Contract.initializes,checked,addr,exec,DSL.Plan.realizes,DSL.Equations.nil_iff,inv]

end Client
end FormalEVM.Flash
