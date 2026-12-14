import FormalEVM.IR.Checked.Update.World

namespace FormalEVM.IR.Checked.Update
open EVM EVM.Deployment
open World.Execution
set_option maxRecDepth 10000

def validates (raw : List Nat) (rt : Bytes) (tag count : Nat) (plan : Plan) : Bool :=
  match DSL.Source.CheckedUpdate.parse raw with
  | .error _ => false
  | .ok s => routed rt s plan && decide (tag = s.selector ∧ count = s.stages.length)

structure Certified (raw : List Nat) (init rt : Bytes)
    (baseFee bootFee total tag count : Nat) (plan : Plan) : Prop where
  creation : ∀ i fuel, EVM.run init i fuel = (Proof.boot rt bootFee i).settle fuel
  deployment : ∀ sender addr value fuel access,
    EVM.Deployment.run init sender addr value fuel access =
      if value = 0 then
        install fuel (baseFee + accessFee access) (total + accessFee access) rt (EVM.Deployment.initial addr access)
      else reject fuel (baseFee + accessFee access) (baseFee + 20 + accessFee access) []
  source : ∃ s, (DSL.Source.CheckedUpdate.parse raw).toOption = some s ∧ tag = s.selector ∧
    count = s.stages.length ∧ valid s plan ∧
    ∀ (j : State) (f : World.Frame), j.ledger.code f.codeAt = rt →
      World.Calls.precompile f.codeAt = false →
      Words (plan.keys.map (project j f.owner).current) →
      World.Execution.run j f = bill s plan j f

theorem certify {raw : List Nat} {init rt : Bytes}
    {baseFee bootFee total tag count : Nat} {plan : Plan}
    (creation : ∀ i fuel, EVM.run init i fuel = (Proof.boot rt bootFee i).settle fuel)
    (prices : init.length ≤ 49152 ∧ validCode rt = true ∧ base init = baseFee ∧
      baseFee + bootFee + deposit rt = total)
    (ok : validates raw rt tag count plan = true) :
    Certified raw init rt baseFee bootFee total tag count plan := by
  have initOnly := Proof.Deployment.ofBoot (c:={name:="",methods:=[]})
    (Proof.initSpec (by decide +kernel) rfl rfl rfl) creation prices
  refine ⟨creation,initOnly.receipt,?_⟩
  unfold validates at ok
  cases parsed : DSL.Source.CheckedUpdate.parse raw with
  | error _ => simp [parsed] at ok
  | ok s =>
    simp only [parsed,Bool.and_eq_true,decide_eq_true_eq] at ok
    have proof := ok.1
    simp only [routed,checkedMethod,method,block,Bool.and_eq_true,decide_eq_true_eq] at proof
    exact ⟨s,rfl,ok.2.1,ok.2.2,proof.2.2.2.1.1.1.1.1,fun _ _ => runtime ok.1⟩

end FormalEVM.IR.Checked.Update
