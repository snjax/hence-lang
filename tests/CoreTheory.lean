import Hence.Theory
import Hence.Core.Theory.Project
import Hence.Core.Theory.Refuted
import Hence.Core.Theory.Uncounted

/-! Theorems about specifications, without any code. Contracts that have nothing in common go through the same command
and the same theorems about histories. -/
open Hence.Core

/-! The library and the search for counterexamples know specifications only. Bytecode, gas and the layout of the storage belong to other modules. What one
contract hears of another one travels as bytes, so these modules about the encoding of calls and answers belong to the meaning. -/
open Lean in
#eval show CoreM Unit from do
  -- `Exec.Abi` takes the type of a log from `EVM.Storage`, and the machine comes along with it.
  -- `by_numbers` brings the arithmetic: Core.Tactic, Core.Math and two modules with lemmas about long products.
  let encoding := [`Hence.EVM.Wide,`Hence.IR.Auto.FullMath,`Hence.Core.Exec.Abi,`Hence.Core.Exec.Answer,`Hence.EVM.Bytes,`Hence.EVM.Keccak,`Hence.EVM.Machine,`Hence.EVM.Replay,`Hence.EVM.Path,`Hence.EVM.Storage]
  for m in (← getEnv).header.moduleNames do
    if (`Hence).isPrefixOf m && !encoding.contains m && !([`Hence.Theory,`Hence.Core.Spec,`Hence.Core.Theory,`Hence.Core.Refute,`Hence.Core.Tactic,`Hence.Core.Math].any (·.isPrefixOf m)) then
      throwError "the theory of specifications imports {m}"

-- `names` is a method here and also something that the import defines
hence_import RingEqual as Ring from "core/small/RingEqual.hence"
hence_import ShareLedger as Ledger from "../examples/auto/ShareLedger.hence"
hence_import Claim from "../examples/auto/Claim.hence"
hence_import Flash from "../examples/pools/Flash.hence"
hence_import Uneven from "core/small/Uneven.hence"
-- numbers such as 10^18 in a division, which nothing may count up to
hence_import LargeDivisor as Large from "core/small/LargeDivisor.hence"
hence_import UpProduct as Up from "core/formulas/UpProduct.hence"

/-- Without units there are no assets, at any time and whoever calls. No line of the source says so. -/
theorem no_units_no_assets (h : Spec.Life Ledger.spec) :
    h.now.issued = 0 → h.now.assets = 0 := by
  refine h.always (I := fun a : Ledger.State => a.issued = 0 → a.assets = 0) ?_ ?_
  · rintro c a _ _ ⟨h⟩ none
    simp only [Ledger.create] at h; omega
  · intro a c m xs b _ _ _ step old none
    each_step step <;> try omega
    -- `redeem`: the last units take everything, since the amount is the greatest possible
    have most := ‹∀ m, m * a.issued ≤ _ → m ≤ _› a.assets
    grind

/-- The name of the method, as it stands in a call, says which case it is. -/
theorem mint_takes_assets {a b : Ledger.State} {c : Spec.Ctx} {name : String} {did : List (Spec.Asked Ledger.State)}
    (step : Ledger.Step a c name did b) (called : name = "mint") : a.assets ≤ b.assets := by
  cases step with
  | mint h => simp only [Ledger.mint] at h; omega
  | _ => simp at called

/-- A step with the name of its method written out is a step of this method only. -/
theorem mint_takes_assets' {a b : Ledger.State} {c : Spec.Ctx} {did : List (Spec.Asked Ledger.State)}
    (step : Ledger.Step a c "mint" did b) : a.assets ≤ b.assets := by
  each_step step
  omega

/-- No sequence of calls raises the reserve. The claim is about one call, the theorem about all sequences. -/
theorem reserve_never_rises {a b : Claim.State} {ts : List Claim.model.Turn} (h : Claim.model.History a ts b) :
    b.reserve ≤ a.reserve := by
  refine h.relates (R := fun a b : Claim.State => b.reserve ≤ a.reserve) (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ _ x y => Nat.le_trans y x) ?_
  intro a c m xs b _ _ _ step
  each_step step <;> omega

/-- A curve keeps its name: `level.le x y A D` is `level([x, y], A) <= D`. Each deposit raises the level, as whole numbers lie between
the old and the new one. -/
theorem deposits_raise_the_level {a b : Uneven.State} {c : Spec.Ctx} {name : String} {did : List (Spec.Asked Uneven.State)}
    (step : Uneven.Step a c name did b) : ∃ A D E, D < E ∧ Uneven.level.le (a.reserve 0) (a.reserve 1) A D ∧
      Uneven.level.ge (b.reserve 0) (b.reserve 1) A E := by
  each_step step
  have old := ‹Uneven.level.le ..›
  exact ⟨_,_,_,‹_ < _›,old,by simp_all⟩

/-- The token of the lender stays the same, although others can call `repay` while the borrower has the money. The claim holds when they
find the contract, so it holds when they leave it, and the rest of `loan` starts from there. -/
theorem same_asset (h : Spec.Life Flash.spec) : h.now.asset = h.start.asset := by
  refine h.history.keeps_during (I := fun a : Flash.State => a.asset = h.start.asset) ?_ rfl
  intro a c m xs b _ _ _ step old
  each_step step <;> simp_all [Spec.Model.Passes]

open Lean in
#eval show CoreM Unit from do
  for t in [``no_units_no_assets,``mint_takes_assets,``mint_takes_assets',``reserve_never_rises,``deposits_raise_the_level,``same_asset] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do
        throwError "{t} rests on {a}"

/-- The report asks which tokens a statement speaks of. This one has the same gain 2^200 times, and each part of it is read once. -/
def many_times : Lean.Expr :=
  let gain := Lean.mkApp4 (Lean.mkConst ``Spec.Life.gain) (Lean.mkConst ``Ring.spec) (.bvar 1) (.bvar 2) (.app (Lean.mkConst `Ring.State.coin) (.bvar 3))
  (List.range 200).foldl (fun e _ => Lean.mkApp2 (Lean.mkConst ``And) e e) gain

open Lean in
#eval show CoreM Unit from do
  let found := Theory.sought (← getEnv) (· == ``Spec.Life.gain) (·.getRoot == `Ring) [many_times]
  unless found.map (·.spec) == [some ``Ring.spec] do throwError "{found.length} gains"

/-! What cannot be imported is refused with a reason. -/

/-- error: ../examples/core/tokens/FixedToken.hence, line 10: unknown name supply -/
#guard_msgs (error, drop info) in
hence_import FixedToken as Fixed from "../examples/core/tokens/FixedToken.hence"
