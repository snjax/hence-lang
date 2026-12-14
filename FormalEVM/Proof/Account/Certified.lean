import FormalEVM.Proof.Account.World

namespace FormalEVM.Proof.Account
open EVM

/-- The certificate binds the original DSL, both byte strings, all execution
    prices, and the external surface. Each variant fixes its own schedule. -/
structure Package (prices : Prices) (c : DSL.Contract) (init rt : Bytes)
    (intrinsic paid fee : Nat) : Prop where
  deployment : Proof.Deployment.Price c init rt intrinsic paid
  precise : DSL.Account.Precise c ∨ prices.late = true
  closedABI : World.Surface.Closed c rt
  model : ∃ slot v u expr guarded,
    DSL.Account.Shape c slot v u expr guarded ∧
    methodID (v ++ "(address)") ≠ methodID (u ++ "(uint256)") ∧
    Refines c slot rt (22113+prices.updateCost+fee) ∧
    Exact prices rt v u expr fee ∧ Live prices rt v u expr fee

variable {c : DSL.Contract} {init rt : Bytes}
  {intrinsic paid fee cost : Nat}
  {m : DSL.Method} {slot viewName updateName : String} {guarded : Bool}

theorem package {prices : Prices}
    (shape : DSL.Account.Shape c slot viewName updateName m.result guarded)
    (distinct : methodID (viewName ++ "(address)") ≠ methodID (updateName ++ "(uint256)"))
    (cheap : prices.viewCost ≤ 20000)
    (later : prices.late = true → guarded = false ∧ 13 ≤ prices.updateCost)
    (precise : DSL.Account.Precise c ∨ prices.late = true)
    (actual : Exact prices rt viewName updateName m.result fee)
    (creation : ∀ i gas, EVM.run init i gas = (Proof.boot rt cost i).settle gas)
    (pricesOk : init.length ≤ 49152 ∧ EVM.Deployment.validCode rt = true ∧
      EVM.Deployment.base init = intrinsic ∧ intrinsic + cost + EVM.Deployment.deposit rt = paid) :
    Package prices c init rt intrinsic paid fee :=
  ⟨Proof.Deployment.ofBoot (fun _ hs _ _ => DSL.Account.initializes shape hs) creation pricesOk,
    precise,closed shape distinct actual,slot,viewName,updateName,m.result,guarded,shape,distinct,
    refineReceipt shape distinct cheap later precise actual,actual,live actual⟩

end FormalEVM.Proof.Account
