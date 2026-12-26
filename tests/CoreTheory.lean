import Hence.Theory

/-! Theorems about specifications, without any code. Contracts that have nothing in common go through the same command
and the same theorems about histories. -/
open Hence.Core

/-! The library knows specifications only. Bytecode, gas and the layout of the storage belong to other modules. -/
open Lean in
#eval show CoreM Unit from do
  for m in (← getEnv).header.moduleNames do
    if (`Hence).isPrefixOf m && !(`Hence.Core.Spec).isPrefixOf m && !(`Hence.Core.Theory).isPrefixOf m && m != `Hence.Theory then
      throwError "the theory of specifications imports {m}"

-- `names` is a method here and also something that the import defines
hence_import Ring from "core/small/RingEqual.hence"
hence_import Ledger from "../examples/auto/ShareLedger.hence"
hence_import Claim from "../examples/auto/Claim.hence"
hence_import Flash from "../examples/pools/Flash.hence"

/-- Without units there are no assets, at any time and whoever calls. No line of the source says so. -/
theorem no_units_no_assets (h : Spec.Life Ledger.spec) :
    h.now.issued = 0 → h.now.assets = 0 := by
  refine h.always (I := fun a : Ledger.State => a.issued = 0 → a.assets = 0) ?_ ?_
  · rintro c a _ _ ⟨h⟩ none
    simp only [Ledger.create] at h; omega
  · intro a c xs b _ _ _ step old none
    cases step with
    | mint h => simp only [Ledger.mint] at h; omega
    | withdraw h => obtain ⟨_,_,_,_,cost,_,_,h⟩ := h; omega
    | @redeem _ _ n _ _ h =>
      obtain ⟨_,_,_,_,amount,⟨_,best⟩,h⟩ := h
      -- the last units take everything, since `amount` is the greatest possible
      have all : n = a.issued := by simp only [none] at h; omega
      have := best a.assets (by simp only [all,Nat.mul_comm a.assets,Nat.le_refl])
      omega
    | _ h => simp_all [Ledger.totalAssets,Ledger.totalUnits,Ledger.balanceOf]

/-- No sequence of calls raises the reserve. The claim is about one call, the theorem about all sequences. -/
theorem reserve_never_rises {a b : Claim.State} {ts : List Claim.model.Turn} (h : Claim.model.History a ts b) :
    b.reserve ≤ a.reserve := by
  refine h.relates (R := fun a b : Claim.State => b.reserve ≤ a.reserve) (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ _ x y => Nat.le_trans y x) ?_
  intro a c xs b _ _ _ step
  cases step with
  | redeem h => simp only [Claim.redeem] at h; omega

/-- The token of the lender stays the same, although others can call `repay` while the borrower has the money. The claim holds when they
find the contract, so it holds when they leave it, and the rest of `loan` starts from there. -/
theorem same_asset (h : Spec.Life Flash.spec) : h.now.asset = h.start.asset := by
  refine h.history.keeps_during (I := fun a : Flash.State => a.asset = h.start.asset) ?_ rfl
  intro a c xs b _ _ _ step old
  cases step with
  | loan h =>
    simp only [Flash.loan,Spec.Asks] at h
    obtain ⟨-,-,-,-,_,-,-,-,-,_,_,rfl,⟨-,n1⟩,_,-,-,-,-,-,-,-,_,_,rfl,⟨-,n2⟩,_,-,-,-,-,-,-,seen,s1,-,-,left,-,_,_,rfl,⟨-,n3⟩,h⟩ := h
    obtain ⟨_,-,-,-,-,-,_,_,rfl,⟨-,n4⟩,_,-,-,-,-,-,-,-,rfl,b1,-⟩ := h
    simp only [Spec.Model.Passes,n1,n2,n3,n4]
    exact ⟨⟨s1.trans old,fun _ => trivial⟩,fun after => b1.trans (after _ (by simp) _ n3)⟩
  | repay h =>
    simp only [Flash.repay,Spec.Asks] at h
    obtain ⟨-,-,-,-,-,-,_,_,rfl,⟨-,n1⟩,_,-,-,-,rfl,b1,-⟩ := h
    simp only [Spec.Model.Passes,n1]
    exact ⟨trivial,fun _ => b1.trans old⟩
  | feesPaid h => simp only [Flash.feesPaid] at h; exact ⟨trivial,fun _ => (show b.asset = a.asset by simp [h]).trans old⟩

open Lean in
#eval show CoreM Unit from do
  for t in [``no_units_no_assets,``reserve_never_rises,``same_asset] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do
        throwError "{t} rests on {a}"

/-! What cannot be imported is refused with a reason. -/

/-- error: ../examples/core/tokens/FixedToken.hence, line 10: unknown name supply -/
#guard_msgs (error, drop info) in
hence_import Fixed from "../examples/core/tokens/FixedToken.hence"
