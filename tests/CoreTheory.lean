import Hence.Theory

/-! Theorems about specifications, without any code. Two contracts that have nothing in common go through the same command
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
    | @redeem _ _ _ n _ _ h =>
      obtain ⟨_,_,_,_,amount,⟨_,best⟩,h⟩ := h
      -- the last units take everything, since `amount` is the greatest possible
      have all : n = a.issued := by simp only [none] at h; omega
      have := best a.assets (by simp only [all,Nat.mul_comm a.assets,Nat.le_refl])
      omega
    | _ h => simp_all [Ledger.totalAssets,Ledger.totalUnits,Ledger.balanceOf]

/-- No sequence of calls raises the reserve. The claim is about one call, the theorem about all sequences. -/
theorem reserve_never_rises {a b : Claim.State} {ts : List Spec.Model.Turn} (h : Claim.model.History a ts b) :
    b.reserve ≤ a.reserve := by
  refine h.relates (R := fun a b : Claim.State => b.reserve ≤ a.reserve) (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ _ x y => Nat.le_trans y x) ?_
  intro a c xs b _ _ _ step
  cases step with
  | redeem h => simp only [Claim.redeem] at h; omega

open Lean in
#eval show CoreM Unit from do
  for t in [``no_units_no_assets,``reserve_never_rises] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do
        throwError "{t} rests on {a}"

/-! What cannot be imported is refused with a reason. -/

/-- error: line 26: other methods can be called while loan waits for another contract (`during`). Theorems about such a contract are not supported yet -/
#guard_msgs (error, drop info) in
hence_import Flash from "../examples/pools/Flash.hence"
