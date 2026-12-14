import PoolViews
import PoolAddress
import FormalEVM.V1.SeedPaths
import FormalEVM.V1.QuoteEntry

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1 (Decodes fee body arg entryCost)
open FormalEVM.DSL.Examples.V1 (Direction)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s : State} {st : Storage.State} {n x y : Nat}
  {d : Direction} {buy : Bool}

def seedSetup (st : Storage.State) := entryCost .seed + (3 + Storage.sloadCost (st.warm 1) + 13)

def seedCheck (s : State) :=
  (Slots.env s).self ≠ (Slots.env s).caller ∧
    0 < arg (Pure.input s) 36 ∧ 0 < arg (Pure.input s) 4

instance (s : State) : Decidable (seedCheck s) := by unfold seedCheck; infer_instance

private theorem positive (s : State) :
    flag ((Slots.env s).self = (Slots.env s).caller) |||
      (flag ((arg (Pure.input s) 36) = 0) ||| flag ((arg (Pure.input s) 4) = 0)) = 0 ↔
      seedCheck s := by
  simp only [Nat.or_eq_zero_iff,seedCheck,flag]
  split <;> split <;> split <;> simp_all; omega

def seedPrice (s : State) (st : Storage.State) (out : Result) : Prop :=
  let amount := seedSetup st
  if st.current 1 = 0 then
    let checked := amount + 23 + 2 + 19
    if seedCheck s then
      Access s (Pure.input s) (checked+5) (checked+5) ⟨300,[0,1],[]⟩ (st.touch 1) out
    else Denied (gas s) (checked+5) out
  else Denied (gas s) (amount+5) out

/-- The initial liquidity path rejects repeated seeds, zero amounts and
    self-calls before the lock. Each rejection has a distinct gas budget. -/
theorem seedEntry (initial : Pure.Entry V1.code s) (budget : gas s < n)
    (free : (lock s).toNat = 0) (ok : Decodes .seed (Pure.input s))
    (mirror : Slots.Mirror s st) : seedPrice s st (reference s n) := by
  let i := Pure.input s
  let e := Slots.env s
  have path := Storage.join (Storage.join (V1.Seed.slot i e st)
    (Storage.loadStep rfl (by simp))) (V1.Seed.issued i e (st.touch 1) (st.current 1))
  have enter := (decoded initial budget free ok).access mirror (Nat.zero_le _)
  have ready := enter.more (Slots.Pool.at275 i) path
  dsimp only [seedPrice]
  split
  next openPool =>
    rw [ite_eq_left openPool] at path
    have read := enter.more (Slots.Pool.at275 i)
      (Storage.join path (V1.Seed.amounts i e (st.touch 1)))
    have owner := read.address rfl (by simp)
    let bad := flag (arg i 36 = 0) ||| flag (arg i 4 = 0)
    have checked := V1.Seed.pool i e (st.touch 1) e.self e.caller bad
    split
    next good =>
      rw [ite_eq_left ((positive s).mpr good)] at checked
      exact owner.more (Slots.Pool.at292 _ _ _ _) (Storage.join checked (V1.Seed.lock _ _ _))
    next badInput =>
      rw [ite_eq_right (mt (positive s).mp badInput)] at checked
      exact (owner.more (Slots.Pool.at292 _ _ _ _) checked).denied (by simp)
  next closed =>
    rw [ite_eq_right closed] at ready
    exact ready.denied (by simp)

private theorem selector (i : Input) (d : Direction) (buy : Bool) :
    Slots.Region V1.code i (body i (V1.Quote.trade d buy)).pc
      (body i (V1.Quote.trade d buy)).stack := by
  cases d <;> cases buy
  · exact Slots.Pool.at183 i
  · exact Slots.Pool.at227 i
  · exact Slots.Pool.at205 i
  · exact Slots.Pool.at251 i

def tradeCost (s : State) (st : Storage.State) (d : Direction) (buy : Bool) (x y : Nat) :=
  let i := Pure.input s
  let e := Slots.env s
  V1.Quote.setupCost d buy + V1.Quote.loadCost st d + 2 +
    (V1.Quote.plan e.self e.caller x y d.inAsset buy.toNat (arg i 4) (arg i 36)).1

def acceptsTrade (s : State) (buy : Bool) (x y : Nat) :=
  let i := Pure.input s
  let e := Slots.env s
  V1.Quote.allowed e.self e.caller x y buy.toNat (arg i 4) (arg i 36)

instance (s : State) (buy : Bool) (x y : Nat) : Decidable (acceptsTrade s buy x y) := by
  unfold acceptsTrade V1.Quote.allowed; dsimp only; split <;> infer_instance

def tradePrice (s : State) (st : Storage.State) (d : Direction) (buy : Bool)
    (x y : Nat) (out : Result) : Prop :=
  let cost := tradeCost s st d buy x y
  if acceptsTrade s buy x y then
    Access s (Pure.input s) cost cost
      (V1.Quote.acceptFrame x y d.inAsset buy.toNat (arg (Pure.input s) 4)) (st.touch 0) out
  else Denied (gas s) (cost+5) out

/-- All four trade selectors, including the large input branch and
    exact-output path, with no precondition on the amount or slippage. -/
theorem tradeEntry (initial : Pure.Entry V1.code s) (budget : gas s < n)
    (free : (lock s).toNat = 0) (ok : Decodes (V1.Quote.trade d buy) (Pure.input s))
    (mirror : Slots.Mirror s st) (slot : st.current 0 = V1.Quote.reserves d x y)
    (bx : x ≤ 10^24) (by' : y ≤ 10^24) :
    tradePrice s st d buy x y (reference s n) := by
  let i := Pure.input s
  let e := Slots.env s
  have enter := (decoded initial budget free ok).access mirror
    (by cases d <;> cases buy <;> exact Nat.zero_le _)
  have selected := enter.more (selector i d buy) (Storage.Path.ofPure (V1.Quote.tradePath d buy i))
  have read := selected.more (Slots.Pool.at458 i _ _) (V1.Quote.load i e st d buy.toNat slot bx by')
  have owner := read.address rfl (by simp)
  have priced := owner.more (Slots.Pool.at486 i _ _ _ _ _ _ _)
    (V1.Quote.checked i e (st.touch 0) e.self d.inAsset buy.toNat bx by')
  change Access s (Pure.input s) (tradeCost s st d buy x y) (tradeCost s st d buy x y)
    (V1.Quote.plan (Slots.env s).self (Slots.env s).caller x y d.inAsset buy.toNat
      (arg (Pure.input s) 4) (arg (Pure.input s) 36)).2 (st.touch 0) (reference s n) at priced
  dsimp only [tradePrice]
  split
  next allowed =>
    rw [V1.Quote.allowed_frame (asset:=d.inAsset) allowed] at priced
    exact priced
  next bad =>
    obtain ⟨stack,small,eq⟩ := V1.Quote.denied_frame (asset:=d.inAsset) bad
    rw [eq] at priced
    exact priced.denied (by omega)

end FormalEVM.Bridge.ERC20.Pool
