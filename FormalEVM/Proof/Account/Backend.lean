import FormalEVM.Proof.Account.Certified
import FormalEVM.Proof.Account.Run
import FormalEVM.Proof.InlineResult
import FormalEVM.Proof.Guarded

namespace FormalEVM.Proof.Account
open EVM
variable {c : DSL.Contract} {slot v u : String} {g : Bool}
  {m : DSL.Method} {b : Bytes} {fee peak : Nat} {expr : DSL.Expr}

theorem Package.exits {schedule : Prices} {init rt : Bytes} {intrinsic paid : Nat}
    (pkg : Package schedule c init rt intrinsic paid fee) :
    ∃ field, c.fields = [field] ∧ Refines c field rt (22113+schedule.updateCost+fee) := by
  obtain ⟨field,_,_,_,_,shape,_,run,_⟩ := pkg.model
  exact ⟨field,congrArg DSL.Contract.fields shape.2.2.2,run⟩

theorem plainPrecise (shape : DSL.Account.Shape c slot v u m.result g)
    (inline : InlinePlain m b fee peak) : DSL.Account.Precise c := by
  refine shape.precise (.inr ?_)
  intro a d n wa wd value
  obtain ⟨r,h,_⟩ := inline.execute a d wa wd [] [] [] (Inline.args a d) [] (by simpa using inline.fits.2)
  have out : m.result.output .uint {args := [a,d]} = some r := h
  obtain ⟨eq,small⟩ := DSL.Cell.output_iff.mp out
  cases value.symm.trans eq
  exact small

theorem bounded (shape : DSL.Account.Shape c slot v u expr g)
    (safe : ∀ i : Input, ∃ bad a, Guarded (x i) (y i) expr bad a) : DSL.Account.Precise c := by
  refine shape.precise (.inr ?_)
  intro a d n wa wd value
  obtain ⟨bad,r,h⟩ := safe (Inline.args a d)
  rw [Inline.first wa,Inline.second wd] at h
  rw [h.eval] at value
  split at value <;> cases value
  exact h.word

variable {plain : Bool}

abbrev Certified (plain : Bool) := Package (prices plain)

theorem certify {c : DSL.Contract} {init rt fragment : Bytes}
    {intrinsic paid cost readSelector updateSelector : Nat}
    {slot viewName updateName : String} {guarded : Bool}
    (shape : DSL.Account.Shape c slot viewName updateName m.result guarded)
    (precise : DSL.Account.Precise c)
    (inlined : InlineResult plain m fragment fee peak)
    (check : readSelector = methodID (viewName ++ "(address)") ∧
      updateSelector = methodID (updateName ++ "(uint256)") ∧ readSelector ≠ updateSelector ∧
      rt = runtime plain readSelector updateSelector fragment ∧
      49 ∈ jumpdests rt ∧ 53 ∈ jumpdests rt)
    (creation : ∀ i gas, EVM.run init i gas = (Proof.boot rt cost i).settle gas)
    (amounts : init.length ≤ 49152 ∧ EVM.Deployment.validCode rt = true ∧
      EVM.Deployment.base init = intrinsic ∧ intrinsic + cost + EVM.Deployment.deposit rt = paid) :
    Certified plain c init rt intrinsic paid fee := by
  obtain ⟨rfl,rfl,distinct,rfl,reject,setter⟩ := check
  exact package (m := m) shape distinct (by change 106 ≤ 20000; decide)
    (by intro h; cases h)
    (.inl precise) (run (methodID_lt _) (methodID_lt _) reject setter inlined) creation amounts

end FormalEVM.Proof.Account
