import FormalEVM.IR.Auto.ProxyAdmin

/- Execute the bytes in both proxy modes. The check uses neither the
   computed cost nor the generated receipt for its expectations. -/
namespace FormalEVM.TestProxyAdmin
open World World.Execution Proof.Account.Proxy

def host : Address := 100
def user : Address := 101

def casesFor (wide : Bool) : Bool := Id.run do
  let d : Config := ⟨102,103,104,wide⟩
  let j : State := {ledger := {state := {}, code := fun a =>
    if a = host then d.gatedRuntime else []}}
  let busy : State := {j with ledger := {j.ledger with state :=
    {transient := fun a k => if a = host ∧ k = 0 then 1 else 0}}}
  let f : Frame := ⟨host,host,d.admin,0,EVM.write 4 selector,22283,false⟩
  let check := fun (s : State) (i : Frame) (exit : Exit) (left version : Nat) =>
    match Execution.run s i with
    | none => false
    | some o => o.exit == exit && o.gasLeft == left && o.observed.isEmpty &&
      o.pending.ledger.state.current host tag == version &&
      o.pending.ledger.state.current d.first tag == 0
  let some first := Execution.run j f | return false
  return check j f (.returned []) 0 1 &&
    check j {f with gas := 22282} .exception 0 0 &&
    check j {f with readOnly := true} .exception 0 0 &&
    check j {f with sender := user, gas := 180} (.reverted []) 0 0 &&
    check j {f with sender := user, gas := 179} .exception 0 0 &&
    check j {f with value := 1, gas := 181} (.reverted []) 1 0 &&
    check j {f with gas := 114} .exception 0 0 &&
    check busy {f with gas := 120} (.reverted []) 0 0 &&
    check busy {f with gas := 119} .exception 0 0 &&
    check first.pending {f with gas := 2483} .exception 0 1 &&
    check first.pending {f with gas := 2484} (.returned []) 2201 1

example : [false,true].all casesFor = true := by native_decide

end FormalEVM.TestProxyAdmin
