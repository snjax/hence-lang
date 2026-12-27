import Hence.Theory

/-! Trades along a curve that the source declares, proved from the source. The contracts have three curves in four arrangements,
two or three tokens, reserves in a table or in fields of their own. The tactic knows none of them. -/
open Hence.Core

hence_import ThreePool from "../examples/core/ThreePool.hence"
hence_import Exchange from "../examples/core/Exchange.hence"
hence_import CurvePool as Stable from "core/theorems/CurvePool.hence"
hence_import CurvePoolRoundedUp as StableUp from "core/theorems/CurvePoolRoundedUp.hence"
hence_import CurveProduct as Product from "core/theorems/CurveProduct.hence"

/-- Whoever trades alone, while the amplification rests, wins none of the three tokens without losing another. -/
theorem three_pool : NoArbitrage ThreePool (token 0) (token 1) (token 2) using exchange
    if fun s => s.startA = s.endA ∧ s.token 0 ≠ s.token 1 ∧ s.token 0 ≠ s.token 2 ∧ s.token 1 ≠ s.token 2 := by auto_hence

/-- `fund` only pays in. The constructor asks for three different tokens, so this needs no premise. -/
theorem exchange : NoArbitrage Exchange (token 0) (token 1) (token 2) using exchange, fund := by auto_hence

theorem stable : NoArbitrage Stable left right using sell, buy, add := by auto_hence
theorem product : NoArbitrage Product left right using sell, buy := by auto_hence

/--
error: not proved. Tried: trades along the curve level
sell: could not show that level never falls
-/
#guard_msgs in
example : NoArbitrage StableUp left right using sell, buy := by auto_hence

/-- info: product : NoArbitrage Product left right using sell, buy -/
#guard_msgs in
#check (product)

/-- error: Exchange has no method swap -/
#guard_msgs in
example : NoArbitrage Exchange (token 0) (token 1) using swap := by auto_hence

open Lean in
#eval show CoreM Unit from do
  for t in [``three_pool,``exchange,``stable,``product] do
    for a in ← collectAxioms t do
      unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do
        throwError "{t} rests on {a}"
