import FormalEVM.Flash.ClientSpec
import FormalEVM.Flash.Client

namespace FormalEVM.Flash.Client

open DSL DSL.Examples
set_option maxRecDepth 12000
set_option maxHeartbeats 750000

def request (z : DSL.State) (n b : Nat) : Context :=
  {read := z,sender := 256,args := [n,b]}

def payEffect (n : Nat) : Effect :=
  .call 256 ⟨"repay",[.uint],.bool,.nonpayable⟩ [n] (.certified "Flash") .closed (.returned 1)

def plan (n b : Nat) : Plan := {result := .success 1,trace := [payEffect n,payEffect b]}

private theorem pay_def (h) : RepaymentABI.select "repay" .bool h =
    ⟨"repay",[.uint],.bool,.nonpayable⟩ := rfl

private def method := (FlashClient.method "onFlash").getD FlashClient.initializer

def Model (n b : Nat) :=
  ∀ z o t, FlashClient.admits "onFlash" (request z n b) [.returned 1,.returned 1] o t ↔
    o = (plan n b).toOutcome ∧ t = z

theorem specification {n b : Nat} (word : n < 2^256) (fits : b < 2^256) :
    Model n b := by
  intro z o t
  have exec : method.execute (request z n b) [.returned 1,.returned 1] = some (plan n b) := by
    simp [method,Contract.method,FlashClient,request,Method.execute,Signature.accepts,
      Ty.fits,fits,word,List.foldlM,DSL.Frame.step,DSL.Frame.apply,enabled,Expr.eval,
      DSL.Frame.interact,wireArgs,Expr.output,DSL.Frame.close,Method.outputValue,
      underfunded,plan,payEffect,pay_def]
  have inv := Contract.stateless_invariant (contract := FlashClient) rfl rfl
  have checked : FlashClient.valid = true := by decide +kernel
  have ok : Ty.address.fits (request z n b).sender = true := by simp [Ty.fits,request]
  unfold Contract.admits
  rw [show FlashClient.method "onFlash" = some method from rfl]
  simp [exec,ok,checked,inv]
  simp [Plan.realizes,plan,Equations.nil_iff,inv,request]

theorem abi : FlashClient.abi.functions = [World.Examples.Flash.onFlash.method] := by decide +kernel

end FormalEVM.Flash.Client
