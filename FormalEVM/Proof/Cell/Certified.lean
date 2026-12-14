import FormalEVM.Proof.Cell.World

namespace FormalEVM.Proof.Cell
open EVM

/-- The certificate binds the original DSL, both byte strings, all execution
    prices, and the external surface. Each variant fixes its own schedule. -/
structure Package (prices : Prices) (c : DSL.Contract) (init rt : Bytes)
    (intrinsic paid fee : Nat) : Prop where
  deployment : Proof.Deployment.Price c init rt intrinsic paid
  closedABI : World.Surface.Closed c rt
  model : ∃ slot v u expr guarded,
    DSL.Cell.Shape c slot v u expr guarded ∧
    methodID (v ++ "()") ≠ methodID (u ++ "(uint256)") ∧
    Refines c slot rt (22113+prices.updateCost+fee) ∧
    Exact prices rt v u expr fee ∧ Live prices rt v u expr fee

variable {c : DSL.Contract} {init rt fragment : Bytes}
  {intrinsic paid fee peak cost readSelector updateSelector : Nat}
  {m : DSL.Method} {slot viewName updateName : String} {guarded : Bool}

theorem package {prices : Prices}
    (shape : DSL.Cell.Shape c slot viewName updateName m.result guarded)
    (distinct : methodID (viewName ++ "()") ≠ methodID (updateName ++ "(uint256)"))
    (cheap : prices.viewCost ≤ 20000)
    (later : prices.late = true → guarded = false ∧ 13 ≤ prices.updateCost)
    (actual : Exact prices rt viewName updateName m.result fee)
    (creation : ∀ i gas, EVM.run init i gas = (Proof.boot rt cost i).settle gas)
    (pricesOk : init.length ≤ 49152 ∧ EVM.Deployment.validCode rt = true ∧
      EVM.Deployment.base init = intrinsic ∧ intrinsic + cost + EVM.Deployment.deposit rt = paid) :
    Package prices c init rt intrinsic paid fee :=
  ⟨Proof.Deployment.ofBoot (fun _ hs _ _ => DSL.Cell.initializes shape hs) creation pricesOk,
    closed shape distinct actual,slot,viewName,updateName,m.result,guarded,shape,distinct,
    refineReceipt shape distinct cheap later actual,actual,live actual⟩

abbrev Certified := Package standard

theorem certify
    (shape : DSL.Cell.Shape c slot viewName updateName m.result guarded)
    (inlined : Proof.Inline m fragment fee peak)
    (check : readSelector = methodID (viewName ++ "()") ∧
      updateSelector = methodID (updateName ++ "(uint256)") ∧ readSelector ≠ updateSelector ∧
      peak < 1024 ∧ rt = runtime readSelector updateSelector fragment ∧
      39 ∈ jumpdests rt ∧ 43 ∈ jumpdests rt)
    (creation : ∀ i gas, EVM.run init i gas = (Proof.boot rt cost i).settle gas)
    (prices : init.length ≤ 49152 ∧ EVM.Deployment.validCode rt = true ∧
      EVM.Deployment.base init = intrinsic ∧ intrinsic + cost + EVM.Deployment.deposit rt = paid) :
    Certified c init rt intrinsic paid fee := by
  obtain ⟨rfl,rfl,distinct,room,rfl,reject,setter⟩ := check
  exact package (m := m) shape distinct (by decide)
    (by intro h; cases h)
    (run (methodID_lt _) (methodID_lt _) reject setter inlined room) creation prices

end FormalEVM.Proof.Cell
