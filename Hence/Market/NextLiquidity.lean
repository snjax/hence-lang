import Hence.Market.NextSwap
/-! Exact forecasts for deposits and withdrawals. The full audited DSL state
    is a proof witness. The evaluator reads the fields it needs from storage. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay
open World World.Execution
open Liquidity
open DSL.Exchange.Full.Liquidity (addActive removeActive)
open Route.Costed (address address_eq)
attribute [local irreducible] run project Exact.low Gate.rejected writeThen pass fetchResult moreResult debitResult burnResult depositResult withdrawResult
attribute [local irreducible] DSL.Exchange.Full.Liquidity.proportion Exchange.Proportion.fee
set_option maxHeartbeats 180000
set_option maxRecDepth 48000

private structure LPRead (s t : DSL.State) : Prop where
  shares : DSL.LP.supply s = DSL.LP.supply t
  funds : ∀ a : Address, DSL.LP.balance s a.val = DSL.LP.balance t a.val
  token : DSL.Exchange.token s = DSL.Exchange.token t
  factory : DSL.Exchange.factory s = DSL.Exchange.factory t

variable {s t : DSL.State}

private theorem LPRead.more (h : LPRead s t) (j : State) (p : Process) (asset : Address) (m : EVM.Bytes) (n l : Nat) :
    moreResult j s p asset m n l = moreResult j t p asset m n l := by
  simp only [moreResult, holder, h.shares, h.funds] <;> rfl

private theorem LPRead.debit (h : LPRead s t) (j : State) (p : Process) (asset : Address) (m : EVM.Bytes) (n l : Nat) :
    debitResult j s p asset m n l = debitResult j t p asset m n l := by
  simp only [debitResult, holder, h.shares, h.funds] <;> rfl

private theorem LPRead.burn (h : LPRead s t) (j : State) (p : Process) (asset : Address) (m : EVM.Bytes) (n l : Nat) :
    burnResult j s p asset m n l = burnResult j t p asset m n l := by
  simp only [burnResult, payableFrame, holder, h.shares, h.funds, h.debit] <;> rfl

private theorem LPRead.deposit (h : LPRead s t) (j : State) (p : Process) (asset : Address) (m : EVM.Bytes) (n : Nat) :
    depositResult j s p asset m n = depositResult j t p asset m n := by
  unfold depositResult
  rw [h.shares]
  split <;> simp only [h.more]

private theorem LPRead.withdraw (h : LPRead s t) (j : State) (p : Process) (asset : Address) (m : EVM.Bytes) (n : Nat) :
    withdrawResult j s p asset m n = withdrawResult j t p asset m n := by
  have step (x : Option (Nat × Nat)) :
      withdrawChoice j s p asset m x = withdrawChoice j t p asset m x := by
    cases x with
    | none => rfl
    | some pair =>
      rcases pair with ⟨eth,tokens⟩
      simp only [withdrawChoice, h.shares, h.burn]
  unfold withdrawResult
  rw [h.shares, step]

private theorem LPRead.add (h : LPRead s t) (j : State) (p : Process) (target asset : Address) :
    addResult j s p target asset = addResult j t p target asset := by
  simp only [addResult, addReady, addActive, h.shares, h.token, h.factory, moreCall, h.deposit]

private theorem LPRead.remove (h : LPRead s t) (j : State) (p : Process) (asset : Address) :
    removeResult j s p asset = removeResult j t p asset := by
  simp only [removeResult, removeReady, removeActive, h.shares, lessCall, h.withdraw]

def liquidityRows := Operation.all.filter fun
  | .liquidity .. => true
  | _ => false

def liquidityRow (f : Frame) :=
  liquidityRows.find? (fun x => IR.Region.sig (Pure.input f) == x.row.tag)

def position (j : State) (f : Frame) (s : DSL.State) (add : Bool) :=
  let asset := address (DSL.Exchange.token s)
  if add then routeResult j f 1501 (fun p =>
    addResult j s p (address (DSL.Exchange.factory s)) asset)
  else routeResult j f 1774 (fun p => removeResult j s p asset)

def evaluateLiquidity (j : State) (f : Frame) : Option (Option Outcome) :=
  (liquidityRow f).bind fun
    | .liquidity add => some (position j f (projected j f) add)
    | _ => none

attribute [local irreducible] routeResult addResult removeResult

private theorem exactLiquidity {live : LP.Scope} {j : State} {f : Frame} {r : Option Outcome}
    (h : Ready live j f s) (pass : evaluateLiquidity j f = some r) :
    run j f = r := by
  have same : LPRead (projected j f) s :=
    ⟨projectedSupply h,projectedBalance h,projectedToken h,projectedFactory h⟩
  have asset : address (DSL.Exchange.token (projected j f)) =
      (⟨DSL.Exchange.token s,h.valid.metadata.token⟩ : Address) := by
    rw [same.token]
    exact Fin.ext (address_eq h.valid.metadata.token)
  have target : address (DSL.Exchange.factory (projected j f)) =
      (⟨DSL.Exchange.factory s,h.valid.metadata.factory⟩ : Address) := by
    rw [same.factory]
    exact Fin.ext (address_eq h.valid.metadata.factory)
  unfold evaluateLiquidity liquidityRow at pass
  obtain ⟨op,found,done⟩ := Option.bind_eq_some_iff.mp pass
  cases op with
  | liquidity deposit =>
    have selected := List.find?_some found
    have hit := Operation.hit (x := .liquidity deposit) (i := Pure.input f)
      (eq_of_beq selected)
    cases deposit
    · have out := Option.some.inj done
      simp only [position, Bool.false_eq_true, ↓reduceIte, asset, same.remove] at out
      exact (h.metered.remove hit).trans out
    · have out := Option.some.inj done
      simp only [position, ↓reduceIte, asset, target, same.add] at out
      exact (h.metered.add hit).trans out
  | _ => contradiction

def liquidity := runForecast evaluateLiquidity

def LiquidityCalls := Forecast evaluateLiquidity

theorem liquidityCalls {who : List Nat} {owner : Address} {k : State}
    (img : k.ledger.code owner = code) (native : World.Calls.precompile owner = false)
    (valid : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Exchange.Represents (fun a b => (a,b) ∈ AddressBook.pairs who) (project k owner) s)
    (sep : LP.Separate (fun a b => (a,b) ∈ AddressBook.pairs who)) :
    LiquidityCalls who owner k :=
  forecasted img native valid clean rep sep exactLiquidity

end Hence.Market.Replay.Next
