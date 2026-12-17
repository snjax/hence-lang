import FormalEVM.CurveLP.Replay
import FormalEVM.CurveLP.Bootstrap
import FormalEVM.CurveLP.Catalog

/-! Exercise the actual specialized LP image against the Bounded source.
    Include two different instances and a successful child in a reverted
    parent. Reusing the pending state on rollback must be detected. -/
namespace TestLeafReplay
open FormalEVM World World.Execution IR.Auto.Batch LeafReplay

private def lp := CurveLP.Replay.model 2 []
  "Curve.fi DAI/USDC/USDT".toUTF8.toList "3Crv".toUTF8.toList 18 0

private def boot (j : State) (books : Books) (token : Address) : Except String (State × Books) := do
  let .created code post gas := Creation.run CurveLP.init ⟨0,101,token,0,12000000,[]⟩
    | throw "creation failed"
  if code != CurveLP.code then throw "runtime differs"
  let t : ProjectReplay.Transaction :=
    ⟨some 2,101,token,[],12000000,gas,0,.returned code,post.logs,[],[],[]⟩
  let next := Creation.activate token code post j.ledger {}
  return (next, ← inspect [lp] t next none books)

private def call (sender : Address) (sig : String) (xs : List Nat) : World.Frame :=
  ⟨303,303,sender,0,EVM.write 4 (EVM.methodID sig) ++ xs.flatMap (EVM.write 32),200000,false⟩

private def covers := CurveLP.External.catalog.covers 303
private def issue := call 101 "mint(address,uint256)" [101,100]
private def setup := call 101 "set_minter(address)" [202]

-- No balance or allowance may be introduced even at addresses which
-- never occur in the replay. Check the storage domain and rollback guards.
private def localInit (k : Nat) (v : UInt8 := 1) :=
  let code : EVM.Bytes := [0x60,v,0x7f] ++ EVM.write 32 k ++ [0x55,0x00]
  ProjectReplay.Shield.checkCreate CurveLP.Bootstrap.protectedKeys code ⟨0,101,303,0,1000000,[]⟩

#guard localInit 0
#guard localInit CurveLP.nameKey
#guard !localInit (LP.units 0)
#guard !localInit (LP.units (2^160-1))
#guard !localInit (LP.limit 123 987)
#guard !localInit (LP.units 1) 0

private def initialized (issuer : Address) (frames : List Frame) : Bool := Id.run do
  let .created code post _ := Creation.run CurveLP.init ⟨0,101,303,0,12000000,[]⟩ | return false
  let entry := Creation.activate 303 code post {state := {}} {}
  let scalar := CurveLP.Bootstrap.metadata issuer
    "Curve.fi DAI/USDC/USDT".toUTF8.toList "3Crv".toUTF8.toList 18
  return ProjectReplay.Shield.prepared CurveLP.Bootstrap.protectedKeys 303 scalar entry
    (frames.map fun f => {frame := f, opening := some {}})

#guard initialized 101 []
#guard initialized 202 [setup]
#guard !initialized 101 [setup]
#guard !initialized 101 [issue]
#guard !initialized 101 [{setup with gas := 2}]

-- Inputs alone select the proof. Low gas and a static parent need no extra
-- assumptions. Reject malformed ABI, value and unrelated LP methods.
#guard covers [issue,call 202 "totalSupply()" [],call 202 "burnFrom(address,uint256)" [101,4]]
#guard covers [{issue with gas := 2,readOnly := true},{setup with owner := 404,codeAt := 404}]
#guard covers [{issue with data := issue.data ++ [0xff]}]
#guard covers [issue,setup]
#guard !covers [issue,call 101 "set_minter(address)" [2^160]]
#guard !covers [{setup with data := setup.data.take 35}]
#guard !covers [{issue with value := 1}]
#guard !covers [{issue with data := issue.data.take 67}]
#guard !covers [call 101 "mint(address,uint256)" [2^160,1]]

private def movement := call 101 "transfer(address,uint256)" [102,7]
private def grant := call 101 "approve(address,uint256)" [202,1]
private def limits := call 202 "allowance(address,address)" [101,202]

-- The original catalog remains usable with arbitrary sparse scopes. The
-- extension reads any allowance and cannot certify an allowance write.
#guard !CurveLP.External.core.covers 303 [limits]
#guard covers [issue,movement,call 101 "balanceOf(address)" [102],limits]
#guard covers [{movement with readOnly := true},{movement with gas := 0}]
#guard !covers [call 101 "balanceOf(address)" [2^160]]
#guard !covers [call 101 "allowance(address,address)" [101,2^160]]
#guard !covers [call 101 "transfer(address,uint256)" [2^160,1]]
#guard !covers [grant]
#guard !covers [call 202 "transferFrom(address,address,uint256)" [101,102,1]]

private def nested (f : Frame) (answer : Exit) :=
  let outer := {issue with owner := 202, codeAt := 202}
  let receipt : Outcome := ⟨{ledger := {state := {}}},.reverted [],1,[⟨.call 0,f,answer,0⟩]⟩
  ProjectReplay.frames [{frame := outer}] [receipt]

-- Even a reverted parent cannot hide an unsupported invocation. Supplied
-- answer bytes cannot grant or revoke eligibility for the proof.
#guard covers (nested issue (.returned [0xff]))
#guard covers (nested issue .exception)
#guard covers (nested setup (.returned []))
#guard covers (nested setup (.reverted []))
#guard !covers (nested {setup with value := 1} (.returned []))
#guard covers (nested movement .exception)
#guard !covers (nested grant (.returned (EVM.write 32 1)))

private def restricted := (CurveLP.External.withKeys ⟨[(101,202)],by native_decide⟩).covers 303
#guard restricted (nested grant (.returned (EVM.write 32 1)))
#guard restricted (nested grant .exception)
#guard !restricted (nested {grant with sender := 404} (.returned (EVM.write 32 1)))
#guard !restricted (nested {grant with sender := 404} .exception)

private def series : List World.Frame := [
  call 101 "mint(address,uint256)" [101,100],
  call 101 "name()" [], call 101 "symbol()" [], call 101 "decimals()" [],
  call 101 "minter()" [], call 101 "totalSupply()" [],
  call 101 "transfer(address,uint256)" [102,10],
  call 101 "approve(address,uint256)" [103,7],
  call 103 "transferFrom(address,address,uint256)" [101,104,4],
  call 101 "allowance(address,address)" [101,103],
  call 101 "balanceOf(address)" [104],
  call 101 "burnFrom(address,uint256)" [101,1],
  call 101 "set_minter(address)" [202]]

private def rejected {α : Type} (x : Except String α) (reason : String) : Except String Unit := do
  let .error msg := x | throw s!"accepted {reason}"
  if msg != reason then throw msg

private def exercise : Except String Unit := do
  let (j,bs) ← boot {ledger := {state := {}}} [] 303
  let (j,bs) ← boot j bs 404
  if (tags lp).length != 13 || !(tags lp).all (fun s => series.any (fun f => EVM.read 4 f.data == s))
    then throw "missing coverage"
  let mut state := j
  let mut books := bs
  for f in series do
    let entry := Opening.enter {} state
    let some (o,node) := LeafReplay.run entry f | throw "unsupported execution"
    if !o.exit.success then throw s!"failed selector {EVM.read 4 f.data}"
    books ← visit 10 books node
    state := o.pending
  let some i := books.lookup 303 | throw "missing instance"
  let some other := books.lookup 404 | throw "missing second instance"
  if DSL.LP.allowance (ServiceState.read i.book) 101 103 != 3 ||
    DSL.LP.balance (ServiceState.read i.book) 104 != 4 ||
    DSL.LP.supply (ServiceState.read other.book) != 0 then throw "wrong final book"
  let entry := Opening.enter {} state
  let mint := call 101 "mint(address,uint256)" [101,5]
  let some (fail,node) := LeafReplay.run entry mint | throw "unsupported mint"
  if fail.exit.success then throw "accepted former issuer"
  let _ ← visit 10 books node
  let f := {mint with sender := 202}
  let some (o,child) := LeafReplay.run entry f | throw "unsupported mint"
  if !o.exit.success then throw "rejected new issuer"
  -- Forward calldata to 303, discard its result and revert. The child's
  -- successful mint must still be checked, including its Transfer event.
  let forward : Bytes := [0x36,0x5f,0x5f,0x37,0x5f,0x5f,0x36,0x5f,0x5f,
    0x61,0x01,0x2f,0x5a,0xf1,0x50,0x5f,0x5f,0xfd]
  let parent := {f with owner := 202,codeAt := 202,sender := 101}
  let code := entry.ledger.code
  let parentEntry := {entry with ledger := {entry.ledger with
    code := fun a => if a == 202 then forward else code a}}
  let some (rollback,tree) := LeafReplay.run parentEntry parent | throw "unsupported parent"
  let .frame _ _ _ [(.call 0,.frame _ _ effect [] writes)] _ := tree | throw "missing mint"
  if !writes.persistent.contains 1 then throw "untracked mint"
  if !effect.exit.success || rollback.exit != .reverted [] then throw "invalid rollback"
  let restored ← visit 10 books tree
  let some first := restored.lookup 303 | throw "lost leaf"
  if first.book != i.book then throw "child state leaked"
  rejected (visit 10 books (.frame entry parent {o with exit := .reverted []} [(.call 0,child)] {}))
    "leaf slot 1 differs"
  rejected (visit 10 books (.frame entry parent rollback [(.call 0,
    .frame entry f {o with exit := .returned []} [] writes)] {})) "leaf output differs"
  let changed := fun n => if n == 777 then 4 else entry.ledger.state.current 303 n
  rejected (storage i changed [777]) "unmodelled leaf storage change at slot 777"
  storage i changed [777] changed
  let ledger := o.pending.ledger
  let altered := {ledger.state with transient := fun _ _ => 1}
  let post := {o.pending with ledger := {ledger with state := altered}}
  rejected (visit 10 books (.frame entry f {o with pending := post} [] {transient := [42]}))
    "unrestored leaf transient storage at slot 42"
  rejected (invoke i f o.exit []) "leaf logs differ"
  rejected (invoke i f (.returned []) o.pending.ledger.state.logs) "leaf output differs"
  rejected (invoke i (call 101 "set_name(string,string)" []) (.reverted []) [])
    "unsupported leaf selector"
  let alias := {lp with
    slot := fun _ => some (LP.units 101)
    observed := [.field "units" 101,.field "units" 102]}
  rejected (storage {i with model := alias} (entry.ledger.state.current 303)) "invalid or aliased leaf slot"
  rejected (storage i (fun n => if n == LP.limit 101 103 then 4 else entry.ledger.state.current 303 n))
    s!"leaf slot {LP.limit 101 103} differs"

example : exercise.toOption.isSome = true := by native_decide
end TestLeafReplay
