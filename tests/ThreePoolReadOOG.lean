import tests.ThreePoolForecast
import Hence.ThreePool.ReadSuccess

/-! Replay the same ABI request at budgets immediately on either side of
the STATICCALL, the child's execution threshold and the final return.
The request pays for its actual gas limit each time. -/
namespace Hence.Tests.PoolForecast.Budgets
open World World.Execution IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed.Calls
open JournalReplay FrameProof DSL.ThreePool ThreePool.MoveForecast ThreePool.ReadForecast

inductive Phase where
  | parent
  | both
  | child
  | resume
  | matchDSL
  deriving BEq, Repr

def phase (o : Outcome) : Phase :=
  if o.exit == .exception then
    if o.observed.isEmpty then .parent
    else if o.observed.any (·.exit == .exception) then .both else .resume
  else if o.observed.any (·.exit == .exception) then .child else .matchDSL

def check (state : Run) (name : String) (args : List Nat) (success : Bool)
    (trials : List (Nat × Phase × Nat)) : IO Unit := do
  let some cs := ThreePool.ReadGas.Coins.table ThreePool.code Token.code | throw <| IO.userError "coins"
  let some ls := ThreePool.ReadGas.Shares.prices ThreePool.code CurveLP.code | throw <| IO.userError "shares"
  let some d := methods.find? (·.header.name == name) | throw <| IO.userError name
  let some b := (cs ++ ls).find? (·.signature == d.header.canonical) | throw <| IO.userError "method"
  let p := state.snapshot
  let coin := targetCoins books who p.book owner state.k state.pool
  let share := targetShares lp p.ledger p.valid owner state.k state.pool
  let limit := b.frame + if success then 0 else 5
  for (g,want,count) in trials ++ [(limit,.matchDSL,b.methods.length)] do
    let label := s!"{name} at {g}"
    let some i := funded user owner (IR.FixedEntry.tag d.header) args g | throw <| IO.userError label
    let predict := fun j => (coin j).orElse fun _ => share j
    let some r := predict i | throw <| IO.userError s!"missing target for {label}"
    if (predict {i with frame := {i.frame with data := i.frame.data.dropLast}}).isSome ||
        (predict {i with fee := some (10^12)}).isSome then
      throw <| IO.userError s!"accepted bad ABI or unpayable {label}"
    let some ([q],k) := ServiceReplay.driveJournal state.k [i] | throw <| IO.userError label
    let o := q.receipt
    let (expected,next) := match r with
      | .done out => (Exit.returned (payload out.values),out.state)
      | .denied bytes => (Exit.reverted bytes,state.pool)
    unless r.success == success && phase o == want &&
        o.observed.length == count && o.observed.all (·.frame.readOnly) &&
        agrees ⟨p,if o.exit.success then next else state.pool,k⟩ do
      throw <| IO.userError s!"{label} expected {repr want}/{count}, got {repr (phase o)}/{o.observed.length}"
    match want with
    | .matchDSL => unless o.exit == expected do throw <| IO.userError label
    | .child =>
      let some last := o.observed.getLast? | throw <| IO.userError label
      let some method := b.methods[count-1]? | throw <| IO.userError label
      let cap := if last.frame.codeAt == lp then ThreePool.ReadGas.Shares.peer.rate method else queryCost method
      unless o.exit == .reverted [] && last.exit == .exception && last.frame.gas < cap &&
          last.gasLeft == 0 && o.observed.dropLast.all (·.exit.success) do
        throw <| IO.userError s!"child attribution for {label}"
    | _ => unless o.exit == .exception && o.gasLeft == 0 do throw <| IO.userError label

-- A proof for each reader must produce a forecast before it checks the
-- actual paid receipt. This test deliberately has no forecast premise.
open JournalReplay.Participants in
example {rate : DSL.Fixed.Header → Nat} {k : State} {target}
    (cert : Budgets rate owner k ThreePool.remoteRows (owner.val ∈ who) target)
    {d} (row : d ∈ pick methods ThreePool.remoteRows) {i}
    (accepted : NextResolved.envelope owner k d i 0) :
    ∃ r, target i = some r ∧ ReadForecast.ReceiptsAt ThreePool.storage rate k i r := by
  obtain ⟨r,hit⟩ := cert.total (by decide) d row i accepted
  exact ⟨r,hit,cert.replay i r hit⟩

-- The priced claim chooses a schedule and obtains a DSL prediction before
-- requiring gas. No receipt, success or oracle hit is supplied by the test.
open JournalReplay.Participants in
example {k : State} {s : Pool} {prices} {book : Books}
    (cert : ReadForecast.FundedRows ThreePool.storage owner k s (pick methods ThreePool.remoteRows)
      prices (coinReader books who book))
    {d} (row : d ∈ pick methods ThreePool.remoteRows) {i}
    (accepted : NextResolved.envelope owner k d i 0) :
    ∃ b ∈ prices, b.signature = d.header.canonical ∧
      ∃ r, ReadForecast.request (coinReader books who book i) k s d b i = some r ∧
        (b.frame + r.padding ≤ i.frame.gas →
          quoteCoins books who book owner k s prices i = some r ∧
          ∃ o, ServiceReplay.driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
            o.exit.success = r.success ∧ PredictedExit ThreePool.storage i.frame.owner (i.credit k) r o) := by
  obtain ⟨b,mem,sig,proof⟩ := cert d row
  exact ⟨b,mem,sig,proof i accepted⟩

def rolesMatch : IO Unit := do
  let some txs := ProjectReplay.materialize images creates | throw <| IO.userError "creates"
  let trace := ProjectReplay.withFunds [(user,10^9),(stranger,10^9)] txs
  let check := ThreePool.MoveFrames.separated images.tail trace
  unless check lp books do throw <| IO.userError "lost constructor bindings"
  -- All three assets have identical bytecode. Distinct addresses alone
  -- would also accept these wrong role assignments.
  if check lp books.reverse || check lp books.tail || check stranger books ||
      check lp (books ++ books) then throw <| IO.userError "accepted the wrong peer roles"

def test : IO Unit := do
  unless coinPlan.aligned (ThreePool.ReadGas.Coins.table ThreePool.code Token.code) &&
      sharePlan.aligned (ThreePool.ReadGas.Shares.prices ThreePool.code CurveLP.code) do
    throw <| IO.userError "source read schedules disagree with runtime prices"
  rolesMatch
  let some (_,k) := deployed | throw <| IO.userError "deploy"
  let .done pool := DSL.ThreePool.init.init ⟨user.val,owner.val,1700000000⟩ args
    | throw <| IO.userError "model"
  let empty : Run := ⟨start who,pool,k⟩
  -- A reader that can recover from a child exception may compute a
  -- different result. The ordinary predictor accepts its success path.
  let some i := funded user owner 0 [0] 0 | throw <| IO.userError "request"
  let reader := coinReader books who empty.snapshot.book i
  let recovery : DSL.Fixed.Flow (DSL.Fixed.Result Pool) :=
    .call ⟨121,Assets.balanceOf,[owner.val]⟩ fun _ => .done {state := pool}
  let predict := ReadForecast.follow reader
  if (predict recovery).isNone || (predict (ReadForecast.strict recovery)).isSome then
    throw <| IO.userError "recovery accepted as unconditional failure"
  check empty "admin_balances" [0] true [
    (0,.parent,0),(7115,.parent,0),(7116,.both,1),(8459,.both,1),(8460,.child,1),
    (9424,.child,1),(9425,.resume,1),(9498,.resume,1),(9499,.matchDSL,1)]
  check empty "get_virtual_price" [] false [(0,.parent,0)]
  let seed ← trial empty user "add_liquidity" [5*10^23,5*10^11,5*10^11,0] true 7
  let trade ← trial seed user "exchange" [0,2,10^21,0] true 2
  check trade "donate_admin_fees" [] true [(9360,.child,1),(18650,.child,2),(27940,.child,3)]
  check trade "get_virtual_price" [] true [(24578,.child,1)]
  check trade "calc_token_amount" [10^18,10^6,10^6,1] true [(27620,.child,1)]
  check trade "calc_withdraw_one_coin" [10^18,0] true [(17805,.child,1)]
  IO.println "ThreePool read shortages and funded results matched paid ledger"

#eval test
end Hence.Tests.PoolForecast.Budgets
