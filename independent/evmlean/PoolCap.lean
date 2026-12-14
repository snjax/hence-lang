import PoolLive

/-! A single sufficient entry budget, including cold slots, for all calls. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1 (Method)
open FormalEVM.DSL.Examples.V1 (Direction)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

private theorem view_le (q : V1.View.Query) (i : Input) (st : Storage.State) :
    viewCost q i st ≤ 5000 := by
  have fee : 120 + V1.fee q.method ≤ 500 := by cases q <;> decide
  have a := Storage.readBound (st.warm 0)
  have b := Storage.readBound (st.warm 1)
  have c := Storage.readBound (st.warm 2)
  have d := Storage.readBound ((st.touch 2).warm 1)
  cases q <;> simp only [viewCost,V1.View.Query.cost,V1.View.shareCost,V1.View.price] <;>
    first | omega | split <;> omega

private theorem seed_le (st : Storage.State) :
    fundedCost (seedSetup st+23+2+19+5) ≤ 146000 := by
  have h : V1.entryCost .seed ≤ 500 := by decide
  have b := Storage.readBound (st.warm 1)
  unfold fundedCost seedSetup V1.Commit.reserve
  omega

private theorem plan_le (pool caller x y asset mode amount limit : Nat) :
    (V1.Quote.plan pool caller x y asset mode amount limit).1 ≤ 203 := by
  dsimp only [V1.Quote.plan,V1.Quote.inputPlan,V1.Quote.outputPlan,V1.Quote.extra]
  split_ifs <;> dsimp only <;> decide

private theorem trade_le (s : State) (st : Storage.State) (d : Direction)
    (buy : Bool) (x y : Nat) : fundedCost (tradeCost s st d buy x y) ≤ 146000 := by
  have setup : V1.Quote.setupCost d buy ≤ 500 := by cases d <;> cases buy <;> decide
  have load : V1.Quote.loadCost st d ≤ 2161 := by
    have slot := Storage.readBound (st.warm 0)
    unfold V1.Quote.loadCost
    split <;> omega
  have plan := plan_le (Slots.env s).self (Slots.env s).caller x y d.inAsset buy.toNat
    (V1.arg (Pure.input s) 4) (V1.arg (Pure.input s) 36)
  dsimp only [fundedCost,tradeCost,V1.Commit.reserve]
  omega

/-- This upper bound is sufficient. The threshold used by progress for
    each read-only entry point is the exact fee of that view. -/
theorem required_le (s : State) (m : Method) (z : DSL.State) :
    required s m z ≤ 146000 := by
  cases m with
  | seed => exact seed_le (Slots.project s)
  | reservesA => exact (view_le .a (Pure.input s) (Slots.project s)).trans (by decide)
  | reservesB => exact (view_le .b (Pure.input s) (Slots.project s)).trans (by decide)
  | totalShares => exact (view_le .shares (Pure.input s) (Slots.project s)).trans (by decide)
  | balanceOf => exact (view_le .units (Pure.input s) (Slots.project s)).trans (by decide)
  | swapA => exact trade_le s (Slots.project s) .aToB false (z (.scalar "reserveA")) (z (.scalar "reserveB"))
  | swapB => exact trade_le s (Slots.project s) .bToA false (z (.scalar "reserveB")) (z (.scalar "reserveA"))
  | buyA => exact trade_le s (Slots.project s) .bToA true (z (.scalar "reserveB")) (z (.scalar "reserveA"))
  | buyB => exact trade_le s (Slots.project s) .aToB true (z (.scalar "reserveA")) (z (.scalar "reserveB"))

end FormalEVM.Bridge.ERC20.Pool
