import PoolRun

/-! Full runtime of the literal nine-entry V1 in EVMLean, in an installed
    two-token topology. Normal and exceptional execution, with arbitrary
    calldata (including dirty address arguments), gas and call depth. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1 (Decodes Method StorageRep arg)
open FormalEVM.V1.View (Query)
open FormalEVM.DSL.Examples.V1 (Direction)
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

variable {s : State} {st : Storage.State} {z : DSL.State} {n x y : Nat}
  {d : Direction} {buy : Bool}

def seed (s : State) (st : Storage.State) (out : Result) : Prop :=
  let amount := seedSetup st
  if st.current 1 = 0 then
    let checked := amount+23+2+19+5
    if seedCheck s then seedRun s (st.touch 1) checked out
    else Denied (gas s) checked out
  else Denied (gas s) (amount+5) out

theorem runSeed (initial : Pure.Entry V1.code s) (budget : gas s < n)
    (free : (lock s).toNat = 0) (ok : Decodes .seed (Pure.input s))
    (mirror : Slots.Mirror s st) (mounted : Mounted s) :
    seed s st (reference s n) := by
  have h := seedEntry initial budget free ok mirror
  dsimp only [seedPrice] at h
  dsimp only [seed]
  split
  next empty =>
    rw [ite_eq_left empty] at h
    split
    next good =>
      rw [ite_eq_left good] at h
      exact seedCalls h mounted
    next bad => rwa [ite_eq_right bad] at h
  next issued => rwa [ite_eq_right issued] at h

def trade (s : State) (st : Storage.State) (d : Direction) (buy : Bool)
    (x y : Nat) (out : Result) : Prop :=
  let cost := tradeCost s st d buy x y
  let amount := arg (Pure.input s) 4
  if acceptsTrade s buy x y then
    tradeRun s (st.touch 0) cost d buy x y
      (V1.Quote.debit x y buy.toNat amount) (V1.Quote.credit x y buy.toNat amount) out
  else Denied (gas s) (cost+5) out

theorem runTrade (initial : Pure.Entry V1.code s) (budget : gas s < n)
    (free : (lock s).toNat = 0) (ok : Decodes (V1.Quote.trade d buy) (Pure.input s))
    (mirror : Slots.Mirror s st) (mounted : Mounted s)
    (slot : st.current 0 = V1.Quote.reserves d x y) (bx : x ≤ 10^24) (by' : y ≤ 10^24) :
    trade s st d buy x y (reference s n) := by
  have h := tradeEntry initial budget free ok mirror slot bx by'
  dsimp only [tradePrice] at h
  dsimp only [trade]
  split
  next good =>
    rw [ite_eq_left good] at h
    exact tradeCalls (d:=d) (buy:=buy) h mounted
  next bad => rwa [ite_eq_right bad] at h

def readOnly (s : State) (st : Storage.State) (z : DSL.State) (q : Query) (out : Result) :=
  let i := Pure.input s
  let cost := viewCost q i st
  Answer s cost cost (write 32 (q.value i z)) (q.after i st) out

def bodyResult (s : State) (st : Storage.State) (z : DSL.State) (m : Method) (out : Result) :=
  let a := z (.scalar "reserveA")
  let b := z (.scalar "reserveB")
  match m with
  | .seed => seed s st out
  | .reservesA => readOnly s st z .a out
  | .reservesB => readOnly s st z .b out
  | .totalShares => readOnly s st z .shares out
  | .balanceOf => readOnly s st z .units out
  | .swapA => trade s st .aToB false a b out
  | .swapB => trade s st .bToA false b a out
  | .buyB => trade s st .aToB true a b out
  | .buyA => trade s st .bToA true b a out

/-- Calldata classification and execution in the same reference machine.
    The outer transaction boundary is not part of EVM.X. The result of a
    failed frame carries no state and is rolled back when the caller
    interprets it. -/
def Classified (s : State) (st : Storage.State) (z : DSL.State) (out : Result) : Prop :=
  (((lock s).toNat ≠ 0 ∨ (Pure.input s).value ≠ 0) ∧ Denied (gas s) 125 out) ∨
  ((lock s).toNat = 0 ∧ (Pure.input s).value = 0 ∧
    (((∀ m, ¬ Decodes m (Pure.input s)) ∧ Denied (gas s) (rejectCost (Pure.input s)) out) ∨
     ∃ m, Decodes m (Pure.input s) ∧ (∀ j, Decodes j (Pure.input s) → j = m) ∧
      bodyResult s st z m out))

theorem complete (initial : Pure.Entry V1.code s) (budget : gas s < n)
    (mirror : Slots.Mirror s st) (mounted : Mounted s) (rep : StorageRep st z)
    (boundA : z (.scalar "reserveA") ≤ 10^24) (boundB : z (.scalar "reserveB") ≤ 10^24) :
    Classified s st z (reference s n) := by
  rcases dispatch initial budget with early | ⟨free,zero,bad | ⟨m,ok,unique,_⟩⟩
  · exact Or.inl early
  · exact Or.inr ⟨free,zero,Or.inl bad⟩
  refine Or.inr ⟨free,zero,Or.inr ⟨m,ok,unique,?_⟩⟩
  cases m with
  | seed => exact runSeed initial budget free ok mirror mounted
  | reservesA => exact views initial budget free .a ok mirror rep
  | reservesB => exact views initial budget free .b ok mirror rep
  | totalShares => exact views initial budget free .shares ok mirror rep
  | balanceOf => exact views initial budget free .units ok mirror rep
  | swapA =>
    exact runTrade (d:=.aToB) (buy:=false) initial budget free ok mirror mounted
      rep.reserves boundA boundB
  | swapB =>
    exact runTrade (d:=.bToA) (buy:=false) initial budget free ok mirror mounted
      rep.reserves boundB boundA
  | buyB =>
    exact runTrade (d:=.aToB) (buy:=true) initial budget free ok mirror mounted
      rep.reserves boundA boundB
  | buyA =>
    exact runTrade (d:=.bToA) (buy:=true) initial budget free ok mirror mounted
      rep.reserves boundB boundA

end FormalEVM.Bridge.ERC20.Pool
