import tests.ThreePoolForecast
import Hence.ThreePool.MoveBudgets

/-! Use the generic variable Flow checker on all six mutable client methods.
The same input and snapshot are used at zero gas, while peers are executing,
at the last parent debit and after it. -/
namespace Hence.Tests.PoolForecast.MoveBudgets
open World World.Execution IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed.Calls
open JournalReplay FrameProof DSL.ThreePool ThreePool.MoveForecast
open Timed.Calls.MoveForecast
open ThreePool.MoveFrames (coinRows mixedRows)

def rows := Timed.Calls.MoveForecast.indices methods ThreePool.groups

#print axioms Hence.ThreePool.MoveForecast.resolveMoves
#print axioms Hence.ThreePool.MoveForecast.everyBudget
#print axioms Hence.ThreePool.MoveForecast.fundedAfter

-- A caller supplies a request and a gas budget. No forecast is assumed.
open JournalReplay.Participants in
example {k : State} {target} (cert : Budgets who owner k target)
    {d} (row : d ∈ pick methods mutableRows) {i}
    (caller : i.frame.sender.val ∈ who) (accepted : NextResolved.envelope owner k d i 0) :
    ∃ r, target i = some r ∧ Timed.Calls.MoveForecast.ReceiptsAt ThreePool.storage k i r := by
  obtain ⟨r,hit⟩ := cert.total (by decide) d row i caller accepted
  exact ⟨r,hit,cert.replay i r hit⟩

-- Check the actual certification mode, not just the ABI names.
example : rows.length = 6 ∧ rows.all (Coverage.sequenceEligible ThreePool.groups) = true ∧
    (coinRows ++ mixedRows).all rows.contains = true :=
  by decide +kernel

inductive Phase where
  | parent
  | both
  | child
  | matchDSL
  deriving BEq, Repr

def phase (o : Outcome) : Phase :=
  let starved := o.observed.any (·.exit == .exception)
  if o.exit == .exception then (if starved then .both else .parent)
  else if starved then .child else .matchDSL

def check (state : Run) (sender : Address) (name : String) (args : List Nat)
    (success : Bool) (count : Nat) (trials : List (Nat × Phase × Nat)) : IO Unit := do
  let some d := methods.find? (·.header.name == name) | throw <| IO.userError name
  let some dom := domain sharesLive lp books who | throw <| IO.userError "domain"
  let target := targetMoves state.snapshot owner state.k state.pool
  let some b := ThreePool.MoveFrames.listed.find? (·.signature == d.header.canonical)
    | throw <| IO.userError s!"missing frame price {name}"
  for (gas,want,n) in trials ++ [(0,.parent,0),(1000000,.matchDSL,count),(b.frame,.matchDSL,count)] do
    let label := s!"{name} at {gas}"
    let some i := funded sender owner (IR.FixedEntry.tag d.header) args gas
      | throw <| IO.userError label
    unless (sender.val ∈ who ∧ owner.val ∈ who ∧ Participants.ready who books = true) do
      throw <| IO.userError s!"participant domain {label}"
    unless decide (Participants.NextResolved.envelope owner state.k d i 0) do
      throw <| IO.userError s!"admission {label}"
    let some r := target i | throw <| IO.userError s!"missing forecast {label}"
    if (target {i with frame := {i.frame with data := i.frame.data.dropLast}}).isSome ||
        (target {i with fee := some (10^12)}).isSome ||
        (target {i with frame := {i.frame with readOnly := true},fee := none}).isSome then
      throw <| IO.userError s!"invalid envelope {label}"
    let prog := Remote.program d state.pool (i.credit state.k) i.frame
    let multi := (pick methods mixedRows).any (·.header.name == name)
    let some p := predict dom multi owner state.snapshot prog | throw <| IO.userError label
    let (expected,next) := match r with
      | .done x => (Exit.returned (payload x.values),x.state)
      | .denied raw => (Exit.reverted raw,state.pool)
    if gas == b.frame then
      let some priced := quoteRequest state.snapshot owner state.k state.pool ThreePool.MoveFrames.listed i
        | throw <| IO.userError s!"no funded prediction {label}"
      let output := fun (r : Disposition Pool) => match r with
        | .done x => Exit.returned (payload x.values)
        | .denied raw => Exit.reverted raw
      unless output priced == expected && output p.out == expected do
        throw <| IO.userError s!"disagreement at the proved gas limit {label}"
    let some ([q],k) := ServiceReplay.driveJournal state.k [i]
      | throw <| IO.userError s!"missing receipt {label}"
    let o := q.receipt
    let observed := o.observed.map fun x => (x.frame.codeAt.val,x.frame.data)
    let calls := p.calls.map fun c => (c.target,Remote.calldata c)
    unless r.success == success && phase o == want && calls.length == count &&
        observed.length == n && observed == calls.take n do
      throw <| IO.userError s!"{label} expected {repr want}/{n}, got {repr (phase o)}/{observed.length}"
    let after := if o.exit.success then Run.mk p.closing next k else {state with k}
    unless agrees after do throw <| IO.userError s!"stored effects {label}"
    match want with
    | .matchDSL => unless o.exit == expected do throw <| IO.userError s!"DSL exit {label}"
    | .parent => unless o.gasLeft == 0 && o.observed.all (·.exit.success) do
        throw <| IO.userError s!"parent debit {label}"
    | .child | .both =>
      let some last := o.observed.getLast? | throw <| IO.userError label
      unless last.exit == .exception && last.gasLeft == 0 && o.observed.dropLast.all (·.exit.success) &&
          (if want == .both then o.gasLeft == 0 else o.exit == .reverted []) do
        throw <| IO.userError s!"child attribution {label}"

def test : IO Unit := do
  let some (unlinked,k) := deployed | throw <| IO.userError "deploy"
  let .done pool := DSL.ThreePool.init.init ⟨user.val,owner.val,1700000000⟩ args
    | throw <| IO.userError "model"
  let empty : Run := ⟨start who,pool,k⟩
  let some dom := domain sharesLive lp books who | throw <| IO.userError "domain"
  -- A reached handler can produce a different result after a failed child.
  -- Rejection must not collide with a genuine DSL reason.
  let recovery : DSL.Fixed.Flow (DSL.Fixed.Result Pool) :=
    .call ⟨121,Assets.balanceOf,[owner.val]⟩ fun _ => .done {state := pool}
  let forecast := predict dom true owner empty.snapshot (σ:=Pool)
  let strict := fun prog => (predict dom true owner empty.snapshot
    (checked (σ:=Pool) prog)).bind (fun p => result p.out)
  if (forecast recovery).isNone || (strict recovery).isSome ||
      (strict (.reason (.text "unhandled child failure"))).isNone then
    throw <| IO.userError "handler filtering"
  let deposit := [5*10^23,5*10^11,5*10^11,0]
  check ⟨start who false,pool,unlinked⟩ user "add_liquidity" deposit false 7 []
  check empty user "add_liquidity" deposit true 7 [
    (124484,.child,5),(248967,.parent,7),(248968,.matchDSL,7)]
  let seed ← trial empty user "add_liquidity" deposit true 7
  let trade ← trial seed user "exchange" [0,2,10^21,0] true 2
  check seed user "exchange" [0,2,10^21,0] true 2 [
    (15873,.parent,0),(15874,.both,1),(30537,.child,1),(30538,.parent,1),
    (57958,.parent,1),(57959,.both,2),(70321,.child,2),(70322,.parent,2),
    (72565,.parent,2),(72566,.matchDSL,2)]
  check seed user "exchange" [2,0,9000000000,0] true 4 [(73770,.parent,4),(73771,.matchDSL,4)]
  check seed user "exchange" [1,2,9000000000,2^256-1] false 1 [(23542,.child,1)]
  check seed stranger "exchange" [2,0,9000000000,0] false 2 []
  check trade user "withdraw_admin_fees" [] true 4 [(20427,.child,2),(40853,.parent,4)]
  check seed user "remove_liquidity" [10^18,0,0,0] true 5 [(44969,.child,3),(89937,.parent,5)]
  check seed user "remove_liquidity_imbalance" [10^18,0,0,10^20] true 3 [(77578,.parent,3)]
  check seed user "remove_liquidity_one_coin" [10^18,0,0] true 3 [(73199,.parent,3)]
  check seed user "add_liquidity" [10^18,0,0,0] true 3 [(39964,.child,2),(79927,.parent,3)]
  IO.println "Variable CALL budgets matched paid ledger"

#eval test

end Hence.Tests.PoolForecast.MoveBudgets
