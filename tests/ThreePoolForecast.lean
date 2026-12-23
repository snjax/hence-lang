import Hence.ThreePool.MoveQuote
import Hence.ThreePool.ReadForecast
import Hence.IR.Auto.Batch.ProjectInputs
import Hence.Token.Image
import Hence.CurveLP.Code
import Hence.CurveLP.Replay

/-! Compare forecasts and actual paid Cancun execution. Build the logical
state from the constructor and approvals, before any client call. Read no
child responses or receipt data to determine a forecast. -/
namespace Hence.Tests.PoolForecast
open World World.Execution IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed.Calls
open JournalReplay FrameProof DSL.ThreePool ThreePool.MoveForecast
open Timed.Calls.MoveForecast

-- Keep the public forecast theorem strong enough to rule out a return
-- with the right ABI data and a different value at any persistent key.
open JournalReplay.Participants in
example {σ : Type} {encode : σ → List Nat} {account : Address} {j : State}
    {r : DSL.Fixed.Result σ} {o : Outcome} (slot : Nat)
    (ok : PredictedExit encode account j (.done r) o) :
    o.pending.ledger.state.current account slot =
      (encode r.state)[slot]?.getD (j.ledger.state.current account slot) :=
  congrFun ok.2 slot

def user : Address := 77
def stranger : Address := 78
def owner : Address := 99
def lp : Address := 120
def books : List ProjectReplay.Book := [⟨121,user⟩,⟨122,user⟩,⟨123,user⟩]
def who := [owner.val,user.val,stranger.val]
def sharesLive : LP.Scope := fun a b => (a,b) ∈ AddressBook.pairs who
def images : ProjectReplay.Images :=
  [(ThreePool.init,ThreePool.code),(Token.init,Token.code),(CurveLP.init,CurveLP.code)]
def args := [user.val,121,122,123,lp.val,2000,4000000,5000000000]
def creates : List ProjectReplay.CreateInput :=
  books.map (fun b => ⟨1,user,b.token,[],12000000,1700000000,[]⟩) ++
  [⟨2,user,lp,[],12000000,1700000000,[]⟩,
   ⟨0,user,owner,args.flatMap (EVM.write 32),12000000,1700000000,[]⟩]

def funded (sender target : Address) (sig : Nat) (words : List Nat) (budget : Nat) :
    Option ServiceReplay.Request :=
  let data := EVM.write 4 sig ++ words.flatMap (EVM.write 32)
  ServiceReplay.Request.funded sender target 0 data
    (budget + Access.intrinsic data) 3 1700000801

def deployed : Option (State × State) := do
  let txs ← ProjectReplay.materialize images creates
  let trace := ProjectReplay.withFunds [(user,10^9),(stranger,10^9)] txs
  let lpModel := CurveLP.Replay.model 2 trace "Curve.fi DAI/USDC/USDT".toUTF8.toList
    "3Crv".toUTF8.toList 18 0
  let roots : List ProjectReplay.Root := ⟨lp,CurveLP.code,some (LeafReplay.tags lpModel)⟩ ::
    books.map (fun b => ⟨b.token,Token.code,none⟩)
  let dep ← deploy images trace roots
  let handoff ← funded user lp 0x1652e9fc [owner.val] 100000
  let approvals ← books.mapM fun b => funded user b.token 0x095ea7b3 [owner.val,2^256-1] 100000
  let (qs,k) ← ServiceReplay.driveJournal dep.entry approvals
  let ([given],linked) ← ServiceReplay.driveJournal k [handoff] | none
  guard (qs.all (·.receipt.exit.success) && given.receipt.exit.success)
  return (k,linked)

def start (us : List Nat) (linked := true) : MoveForecast.Snapshot (roles sharesLive lp books us) shares :=
  let approve := DSL.Examples.Token.Request.approve owner ⟨2^256 - 1, by decide⟩
  let fresh := DSL.Examples.Token.initial user.isLt (by decide)
  let initial := DSL.CurveLP.initial user.val "Curve.fi DAI/USDC/USDT".toUTF8.toList "3Crv".toUTF8.toList 18 0
  have valid : DSL.CurveLP.Valid initial :=
    DSL.CurveLP.Valid.initial user.isLt (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  {book := fun _ => approve.after (DSL.Examples.Token.deployed user.val) user.val false
   ledger := if linked then DSL.CurveLP.appoint initial owner.val else initial
   live := fun _ _ => .call fresh ((approve.exact_iff (isStatic:=false)
     fresh.valid.1 fresh.valid.2 user.isLt).mpr ⟨rfl,rfl⟩)
   valid := by split;exact valid.appoint owner.isLt;exact valid}

open ThreePool.MoveFrames (listed coinRows mixedRows)

structure Run where
  snapshot : MoveForecast.Snapshot (roles sharesLive lp books who) shares
  pool : Pool
  k : State

def input (sender : Address) (name : String) (words : List Nat) : Option ServiceReplay.Request := do
  let d ← methods.find? (·.header.name == name)
  let b ← listed.find? (·.signature == d.header.canonical)
  funded sender owner (IR.FixedEntry.tag d.header) words b.frame

-- Check all pool fields and the touched token/LP books, including the
-- attempted updates of children whose parent later reverted.
def agrees (r : Run) : Bool :=
  let atSlot := r.k.ledger.state.current
  let words := ThreePool.storage r.pool
  let balances := r.snapshot.ledger
  (List.range words.length).map (atSlot owner) == words &&
    atSlot lp 1 == DSL.LP.supply balances &&
    who.all (fun a => atSlot lp (LP.units a) == DSL.LP.balance balances a) &&
    books.all fun b =>
      let s := r.snapshot.book b.token
      who.all fun a =>
        atSlot b.token (Token.balanceSlot a) == s (DSL.Examples.Token.bal a) &&
        atSlot b.token (Token.allowanceSlot a owner.val) == s (DSL.Examples.Token.limit a owner.val)

def trial (state : Run) (sender : Address) (name : String) (words : List Nat)
    (success : Bool) (count : Nat) (childFailed := false) : IO Run := do
  let some i := input sender name words | throw <| IO.userError s!"unknown {name}"
  let some ((multi,d),_) := selection (pick methods coinRows) (pick methods mixedRows) listed i
    | throw <| IO.userError "row"
  let some env := domain sharesLive lp books who | throw <| IO.userError "participant domain"
  let some p := request env multi state.snapshot state.k state.pool d i
    | throw <| IO.userError s!"incomplete forecast for {name}"
  let some r := quoteRequest state.snapshot owner state.k state.pool listed i
    | throw <| IO.userError s!"envelope for {name}"
  let (expected,next) := match r with
    | .done x => (Exit.returned (payload x.values),x.state)
    | .denied raw => (Exit.reverted raw,state.pool)
  let some ([q],k) := ServiceReplay.driveJournal state.k [i]
    | throw <| IO.userError s!"no receipt for {name}"
  let actual := q.receipt
  let calls := actual.observed.map fun o => (o.frame.codeAt.val,o.frame.data)
  let dialogue := p.calls.map fun c => (c.target,Remote.calldata c)
  unless r.success == success && actual.exit == expected && calls.length == count && calls == dialogue &&
      actual.observed.map (·.exit.success) == List.replicate (count - childFailed.toNat) true ++
        (if childFailed then [false] else []) do
    throw <| IO.userError s!"{name} disagrees with EVM"
  let result : Run := ⟨p.closing,next,k⟩
  unless agrees result do throw <| IO.userError s!"{name} storage/rollback"
  return result

def negative (pool : Pool) (k : State) : IO Unit := do
  let some i := input user "add_liquidity" [5*10^23,5*10^11,5*10^11,0]
    | throw <| IO.userError "missing deposit"
  let predict := quoteRequest (start who) owner k pool listed
  -- An unsupported path, including a missing participant, is not a revert.
  if (quoteRequest (start [owner.val]) owner k pool listed i).isSome then
    throw <| IO.userError "accepted an out-of-scope transferFrom"
  let f := i.frame
  for bad in [{i with frame := {f with gas := f.gas - 1}},
      {i with frame := {f with data := f.data.dropLast}},
      {i with frame := {f with data := [0xde,0xad,0xbe,0xef] ++ f.data.drop 4}},
      {i with frame := {f with value := 1}},
      {i with frame := {f with codeAt := lp}},
      {i with frame := {f with readOnly := true},fee := none},
      {i with opening := none,fee := none}, {i with fee := some (10^12)}] do
    if (predict bad).isSome then throw <| IO.userError "quoted outside envelope"
  let some out := predict {i with frame := {f with data := f.data ++ [0xbe,0xef]}}
    | throw <| IO.userError "rejected suffix"
  unless out.success do throw <| IO.userError "suffix changed result"

open ThreePool.ReadForecast (quoteCoins quoteShares)

-- Derive every answer from the same logical state as the transfer tests.
-- Check the actual child addresses and calldata as well as the parent result.
def readTrial (state : Run) (sender : Address) (name : String) (words : List Nat)
    (success : Bool) (targets : List Nat) : IO Unit := do
  let some d := methods.find? (·.header.name == name) | throw <| IO.userError name
  let some coins := ThreePool.ReadGas.Coins.table ThreePool.code Token.code
    | throw <| IO.userError "coin table"
  let some shares := ThreePool.ReadGas.Shares.prices ThreePool.code CurveLP.code
    | throw <| IO.userError "LP table"
  let some b := (coins ++ shares).find? (·.signature == d.header.canonical)
    | throw <| IO.userError s!"missing read schedule for {name}"
  let make := funded sender owner (IR.FixedEntry.tag d.header) words
  let limit := b.frame + if success then 0 else 5
  let some i := make limit | throw <| IO.userError "funding"
  let some low := make (limit - 1) | throw <| IO.userError "low funding"
  let coin := fun us => quoteCoins books us state.snapshot.book owner state.k state.pool coins
  let share := fun t => quoteShares t state.snapshot.ledger state.snapshot.valid owner state.k state.pool
  let forecast := fun j => (coin who j).orElse fun _ => share lp shares j
  if (forecast low).isSome then throw <| IO.userError s!"{name} below proven budget"
  if !targets.isEmpty then
    if (coin [] i).isSome || (share 0 shares i).isSome ||
        (share lp (shares.map fun row => {row with methods := [Assets.issue]}) i).isSome then
      throw <| IO.userError s!"{name} accepted missing key, wrong peer or wrong schedule"
  let some r := forecast i | throw <| IO.userError s!"incomplete forecast for {name}"
  let (expected,next) := match r with
    | .done x => (Exit.returned (payload x.values),x.state)
    | .denied raw => (Exit.reverted raw,state.pool)
  let some ([q],k) := ServiceReplay.driveJournal state.k [i]
    | throw <| IO.userError s!"no receipt for {name}"
  let dialogue := targets.map fun t =>
    (t,if t == lp.val then Remote.calldata ⟨t,Assets.totalSupply,[]⟩
       else Remote.calldata ⟨t,Assets.balanceOf,[owner.val]⟩)
  let calls := q.receipt.observed.map fun o => (o.frame.codeAt.val,o.frame.data)
  unless r.success == success && q.receipt.exit == expected && calls == dialogue &&
      q.receipt.observed.all (fun o => o.frame.readOnly && o.exit.success) &&
      agrees ⟨state.snapshot,next,k⟩ do
    throw <| IO.userError s!"{name} disagrees with EVM"

def test : IO Unit := do
  let some (unlinked,k) := deployed | throw <| IO.userError "deploy"
  let .done pool := DSL.ThreePool.init.init ⟨user.val,owner.val,1700000000⟩ args
    | throw <| IO.userError "model"
  unless agrees ⟨start who,pool,k⟩ do throw <| IO.userError "mismatched model seed"
  negative pool k
  let empty : Run := ⟨start who,pool,k⟩
  readTrial empty user "get_virtual_price" [] false [lp.val]
  readTrial empty user "calc_token_amount" [10^18,50,90,1] false [lp.val]
  -- Before the handoff all three transfers complete, but the LP token
  -- refuses minting. Its parent must revert every intermediate effect.
  let deposit := [5*10^23,5*10^11,5*10^11,0]
  let _ ← trial ⟨start who false,pool,unlinked⟩ user "add_liquidity" deposit false 7 true
  let seed ← trial ⟨start who,pool,k⟩ user "add_liquidity" deposit true 7
  readTrial seed user "get_virtual_price" [] true [lp.val]
  readTrial seed user "calc_token_amount" [10^18,10^6,10^6,1] true [lp.val]
  readTrial seed user "calc_withdraw_one_coin" [10^18,0] true [lp.val]
  readTrial seed user "calc_withdraw_one_coin" [10^18,3] false []
  readTrial seed user "admin_balances" [0] true [121]
  readTrial seed user "admin_balances" [3] false []
  readTrial seed stranger "donate_admin_fees" [] false []
  let _ ← trial seed user "exchange" [1,0,9000000000,0] true 2
  let _ ← trial seed user "exchange" [2,0,9000000000,0] true 4
  let _ ← trial seed user "exchange" [1,2,9000000000,2^256-1] false 1
  let _ ← trial seed user "remove_liquidity_one_coin" [10^18,0,2^256-1] false 1
  let _ ← trial seed user "withdraw_admin_fees" [] true 3
  let _ ← trial seed stranger "withdraw_admin_fees" [] false 0
  let trade ← trial seed user "exchange" [0,2,10^21,0] true 2
  readTrial trade user "admin_balances" [2] true [123]
  readTrial trade user "donate_admin_fees" [] true [121,122,123]
  let _ ← trial trade user "withdraw_admin_fees" [] true 4
  let _ ← trial seed stranger "exchange" [2,0,9000000000,0] false 2 true
  let _ ← trial seed stranger "exchange" [1,0,9000000000,0] false 1 true
  let _ ← trial seed user "exchange" [3,0,9000000000,0] false 0
  let _ ← trial seed user "exchange" [2^128,0,9000000000,0] false 0
  for (name,args,n,m) in [("remove_liquidity",[10^18,0,0,0],5,5),
      ("remove_liquidity_imbalance",[10^18,0,0,10^20],3,2),
      ("remove_liquidity_one_coin",[10^18,0,0],3,2),
      ("add_liquidity",[10^18,0,0,0],3,2)] do
    let restored ← trial seed stranger name args false m true
    let _ ← trial restored user name args true n
  IO.println "ThreePool forecast matched paid ledger"
#eval test
end Hence.Tests.PoolForecast
