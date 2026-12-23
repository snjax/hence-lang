import Hence.DSL.ThreePool.Contract
import Hence.DSL.Fixed.Json

open Hence Hence.DSL Hence.DSL.Fixed Hence.DSL.ThreePool

namespace ThreePoolActions
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

def sample := include_str "../examples/historical/ThreePoolActions.hence"
def parse (src : String) := extensionFor (src.toUTF8.data.toList.map UInt8.toNat)
def rejects (pattern replacement : String) :=
  (parse (sample.replace pattern replacement)).toOption.isNone

#guard (parse (sample.replace "deadline()" "killDeadline()")).toOption.isSome
#guard rejects "external view deadline()" "transition noop() {} external view deadline()"
#guard rejects "postpone_fee" "defer_owner"
#guard rejects "postpone_fee" "kill_me"
#guard rejects "event FeePostponed" "event FeePostponed(indexed UInt, UInt) event FeePostponed"
#guard rejects "indexed UInt, UInt" "UInt, indexed UInt"
#guard rejects "require msg.sender == owner" ""
#guard rejects "feeDeadline >" "ownerDeadline >"
#guard rejects "feeDeadline" "fee"
#guard rejects "feeDeadline + delay" "ownerDeadline + delay"
#guard rejects "extra <=" "extra <"
#guard rejects "killDeadline" "killDeadline + 1"
#guard (parse (sample ++ "garbage")).toOption.isNone

def pool : Pool :=
  { owner := 77, token := 3, coins := zeros, fee := 0, adminFee := 0,
    initialA := 1, futureA := 1, killDeadline := 0, feeDeadline := 3, ownerDeadline := 5 }

def simulated (id sender delay : Nat) (s : Pool := pool) (src : String := sample) := do
  let ext ← (parse src).toOption
  let m ← ext.methods[id]?
  match m.body s ⟨sender,7,100⟩ [delay] with
  | .done r => some (r.state.feeDeadline, r.state.ownerDeadline, r.logs.map Fixed.Log.values)
  | _ => none

#guard simulated 0 77 18 == some (21,5,[[21,18]])
#guard simulated 0 78 18 == none
#guard simulated 0 77 0 == none
#guard simulated 0 77 1 {pool with feeDeadline := 0} == none
#guard simulated 0 77 (2^256-3) == none
#guard simulated 0 77 (2^256-4) == some (2^256-1,5,[[2^256-1,2^256-4]])
#guard simulated 1 77 86400 == some (3,86405,[])
#guard simulated 1 77 86401 == none

-- An ABI-preserving source edit must affect the actual execution relation.
def shorter := sample.replace "86400" "86399"
#guard simulated 1 77 86400 pool shorter == none
#guard simulated 1 77 86399 pool shorter == some (3,86404,[])
-- Neither of these changes affects the ABI. The first also agrees with
-- every recorded postpone_fee call, including the successful 43,200.
def capped := sample.replace "require delay > 0" "require delay > 0 require delay <= 43200"
def silent := sample.replace "emit FeePostponed(feeDeadline + delay, delay)" ""
def exported (src : String) := (interfaceFor (src.toUTF8.data.toList.map UInt8.toNat)).toOption.map
  (fun a => a.json.compress)
#guard exported capped == exported sample && exported silent == exported sample
#guard simulated 0 77 43200 pool capped == simulated 0 77 43200
#guard simulated 0 77 43201 pool capped == none
#guard simulated 0 77 43201 == some (43204,5,[[43204,43201]])
#guard simulated 0 77 43201 pool silent == some (43204,5,[])

-- Authorizations and assignments come from the selected source. Compare the
-- whole post-state so a reset that also clears the other deadline is detected.
def cancel := "contract ThreePool { checked lpRate(x: UInt) = x * 3 / 8
  external release() { require msg.sender == owner feeDeadline = 0 }
}"

def invoke (ms : List (Endpoint Pool)) (name : String) (sender : Nat)
    (s : Pool := pool) (now : Nat := 100) : Option Pool := do
  let m ← ms.find? (·.header.name == name)
  match m.body s ⟨sender,7,now⟩ [] with
  | .done r => guard (r.logs.isEmpty && r.values.isEmpty); return r.state
  | _ => none

def attempt (src : String) (sender : Nat) (name : String := "release") : Option Pool := do
  invoke (← (parse src).toOption).methods name sender

#guard attempt cancel 77 == some {pool with feeDeadline := 0}
#guard attempt cancel 78 == none
#guard attempt (cancel.replace "release" "reset") 77 "reset" == attempt cancel 77
#guard attempt (cancel.replace "feeDeadline" "ownerDeadline") 77 == some {pool with ownerDeadline := 0}
#guard invoke baseMethods "revert_new_parameters" 77 == attempt cancel 77
#guard invoke baseMethods "revert_transfer_ownership" 77 == some {pool with ownerDeadline := 0}
#guard invoke baseMethods "revert_transfer_ownership" 78 == none
#guard invoke baseMethods "revert_new_parameters" 78 == none
#guard ["fee", "killDeadline", "owner", "initialA", "futureA", "initialTime", "futureTime"].all fun field =>
  (parse (cancel.replace "feeDeadline" field)).toOption.isNone
#guard (parse (cancel.replace "require msg.sender == owner" "")).toOption.isNone
#guard (parse (cancel.replace "release" "revert_new_parameters")).toOption.isNone
#guard (parse (cancel.replace "= 0" "= 1")).toOption.isNone
#guard (parse (cancel.replace "= 0" "= 0 ownerDeadline = 0")).toOption.isNone

-- The time limit is exclusive. Clearing the flag stays available after expiry.
def live := {pool with killDeadline := 100, futureOwner := 88}
def paused := {live with killed := true}
#guard ((baseMethods.drop 22).take 4).map (·.header.name) == ["kill_me","unkill_me","coins","balances"]
#guard invoke baseMethods "kill_me" 77 live 99 == some paused
#guard invoke baseMethods "kill_me" 77 live 100 == none
#guard invoke baseMethods "kill_me" 77 live 101 == none
#guard invoke baseMethods "kill_me" 88 live 99 == none
#guard invoke baseMethods "unkill_me" 77 paused (2^256-1) == some live
#guard invoke baseMethods "unkill_me" 88 paused 99 == none

-- Change both the authorizing field and the time bound in the source.
def switches := "contract ThreePool { checked lpRate(x: UInt) = x * 3 / 8
  external halt() {
    require msg.sender == futureOwner
    require block.timestamp < ownerDeadline
    killed = true
  }
  external restart() { require msg.sender == futureOwner killed = false }
}"
def toggle (name : String) (sender now : Nat) (s : Pool := live) (src : String := switches) := do
  invoke (← (parse src).toOption).methods name sender s now

#guard toggle "halt" 88 4 == some paused
#guard toggle "halt" 77 4 == none
#guard toggle "halt" 88 5 == none
#guard toggle "restart" 88 6 paused == some live
def inverted := switches.replace "killed = true" "killed = false"
#guard exported inverted == exported switches
#guard toggle "halt" 88 4 paused inverted == some live
#guard toggle "halt" 88 4 paused == some paused
#guard ["require block.timestamp <= ownerDeadline", "require block.timestamp < futureOwner",
        "require block.timestamp < killed", "require block.timestamp < 5"].all fun bad =>
  (parse (switches.replace "require block.timestamp < ownerDeadline" bad)).toOption.isNone
#guard ["killed = 0", "killed = 1", "killed += true", "killed = killed", "ownerDeadline = true",
        "killed = true feeDeadline = 0", "killDeadline = false"].all fun bad =>
  (parse (switches.replace "killed = true" bad)).toOption.isNone
#guard (parse (switches.replace "require msg.sender == futureOwner" "")).toOption.isNone

-- Source order determines the ABI.
-- The whole reference log ABI, including topic positions, is fixed independently of the parser.
namespace Expected
private def account : Field × Bool := (.scalar .address,true)
private def deadline : Field × Bool := (.scalar .uint,true)
private def u : Field × Bool := (.scalar .uint,false)
private def i : Field × Bool := (.scalar .int128,false)
private def amounts : Field × Bool := (.vector .uint 3,false)

def swap : Fixed.Event := ⟨"TokenExchange",[account,i,u,i,u]⟩
def deposit : Fixed.Event := ⟨"AddLiquidity",[account,amounts,amounts,u,u]⟩
def withdraw : Fixed.Event := ⟨"RemoveLiquidity",[account,amounts,amounts,u]⟩
def withdrawOne : Fixed.Event := ⟨"RemoveLiquidityOne",[account,u,u]⟩
def imbalance : Fixed.Event := ⟨"RemoveLiquidityImbalance",[account,amounts,amounts,u,u]⟩
def queueOwner : Fixed.Event := ⟨"CommitNewAdmin",[deadline,account]⟩
def owner : Fixed.Event := ⟨"NewAdmin",[account]⟩
def queueFee : Fixed.Event := ⟨"CommitNewFee",[deadline,u,u]⟩
def fee : Fixed.Event := ⟨"NewFee",[u,u]⟩
def ramp : Fixed.Event := ⟨"RampA",[u,u,u,u]⟩
def stop : Fixed.Event := ⟨"StopRampA",[u,u]⟩

def builtins := [swap,deposit,withdraw,withdrawOne,imbalance,queueOwner,owner,queueFee,fee,ramp,stop]
end Expected
#guard Events.builtins == Expected.builtins

def eventsFor (src : String) : Option (List Fixed.Event) := do
  let ts ← (Source.tokenize (src.toUTF8.data.toList.map UInt8.toNat)).toOption
  let (es,[]) ← (Projection.Wire.declarations 17 ts).toOption | none
  return es
def eventSample := "event Converted(indexed address, UInt[2], Int@int128, UInt@uint256)"
#guard eventsFor eventSample == some [⟨"Converted",[(.scalar .address,true),(.vector .uint 2,false),
    (.scalar .int128,false),(.scalar .uint,false)]⟩]
#guard (eventsFor (eventSample ++ " " ++ eventSample)).isNone
#guard ["indexed UInt[2]", "UInt[0]", "UInt[3][2]", "Int", "UInt@uint8", "indexed address, indexed UInt, indexed bool",
    "indexed indexed bool", "UInt,", "indexed", "indexed UInt[1]"].all fun t =>
  (eventsFor (eventSample.replace "UInt[2]" t)).isNone
#guard (eventsFor "event if(UInt)").isNone
#guard eventsFor "event Changed(indexed bool) event Idle()" ==
  some [⟨"Changed",[(.scalar .bool,true)]⟩,⟨"Idle",[]⟩]

def shared := include_str "../Hence/DSL/ThreePool/Public.hence"
def ordered (src : String) : Option (List String) := do
  let tokens ← (Source.tokenize (src.toUTF8.data.toList.map UInt8.toNat)).toOption
  let ext ← (publicFor tokens).toOption
  return ext.methods.map (·.header.name)

-- An argument rename and an explicit default width must leave all expanded
-- rows structurally identical. Definitional equality alone can hide an
-- unevaluated projection containing unrelated methods in a header.
namespace HeaderEdit
def tokens : Source.Tokens := by_elab
  let edit := shared.replace "balances(i: UInt) = balances[i]" "balances(index: UInt@uint256) = balances[index]"
  if edit == shared then throwError "missing balances declaration"
  match Source.tokenize (edit.toUTF8.data.toList.map UInt8.toNat) with
  | .ok ts => return Lean.toExpr ts
  | .error reason => throwError "{reason}"
def parts : List Fixed.Event × Source.Tokens := by_elab
  match Events.split tokens with
  | .ok e => return Lean.toExpr e
  | .error reason => throwError "{reason}"
example : (Events.split tokens).toOption = some parts := by decide +kernel
def editedRows (price : Price) (add : Nat → Nat → Option Nat)
    (inv : LiquidityFn) (mintFn : MintFn) (burnFn : BurnFn) :=
  local_endpoints% ((entries price add inv mintFn burnFn parts).toOption.get (by rfl)).methods
def edited := editedRows Math.exchange Checked.add Math.getD_mem Math.mint Math.burn
open Lean in
run_elab do
  let before ← DSL.StaticList.elements (mkConst ``baseMethods)
  let mut hits := 0
  for row in before do
    if let some node := row.find? (fun e => e.isAppOfArity ``DSL.Checked.add 2) then
      if node.appArg!.isLit then
        throwError "noncanonical addend in the expanded endpoints"
      hits := hits + 1
  unless hits ≥ 2 do throwError "missing checked addends"
  let after ← DSL.StaticList.elements (mkConst ``edited)
  unless before == after do throwError "ABI-equivalent edit changed endpoint expressions"
example : edited = baseMethods := rfl
end HeaderEdit

namespace Loop
def funded := {pool with coins := ⟨10,11,12⟩, balances := ⟨50,40,30⟩, futureOwner := 88}
def run (name : String) (sender : Nat) (ms := baseMethods) : Flow (Result Pool) :=
  match ms.find? (·.header.name == name) with
  | some m => m.body funded ⟨sender,7,100⟩ []
  | none => .fail

-- Consume all expected calls in order, including zero-transfer skips.
def check : Flow (Result Pool) → List (Nat × Header × List Nat × Reply) → Option Pool → Bool
  | .call req next, (target,method,args,reply) :: tail, expected =>
    req.target == target && req.method == method && req.args == args && check (next reply) tail expected
  | .done r, [], some s => r.state == s && r.logs.isEmpty && r.values.isEmpty
  | .fail, [], none => true
  | _, _, _ => false

def read (coin n : Nat) := (coin, Assets.balanceOf, [7], Reply.returned [n])
def send (coin n : Nat) (reply : List Nat) := (coin, Assets.transfer, [77,n], Reply.returned reply)
def withdraw := run "withdraw_admin_fees" 77
def donate := run "donate_admin_fees" 77
#guard check withdraw [read 10 53, send 10 3 [1], read 11 40, read 12 33, send 12 3 []] (some funded)
#guard check withdraw [read 10 49] none
#guard check withdraw [read 10 51, send 10 1 [0]] none
#guard check donate [read 10 53, read 11 40, read 12 33] (some {funded with balances := ⟨53,40,33⟩})
#guard check donate [read 10 53, read 11 40, (12,Assets.balanceOf,[7],.returned [])] none
#guard ["donate_admin_fees","withdraw_admin_fees"].all fun method => check (run method 88) [] none

def changed := (shared.replace "withdraw_admin_fees" "sweep").replace
  "require msg.sender == owner\n    for i in coins" "require msg.sender == futureOwner\n    for i in coins"
#guard match (Source.tokenize (changed.toUTF8.data.toList.map UInt8.toNat)).bind publicFor with
  | .ok ext => check (run "sweep" 77 ext.methods) [] none &&
    check (run "sweep" 88 ext.methods) [read 10 50, read 11 40, read 12 30] (some funded)
  | _ => false
#guard [("in coins","in balances"), ("amount > 0","amount >= 0"), ("pay(i, amount)","pay(i, i)"),
        ("adminBalance(i)","adminBalance(j)"), ("balances[i] = funds(i)","coins[i] = funds(i)"),
        ("balances[i] = funds(i)","balances[j] = funds(i)"), ("funds(i)","unknown(i)"),
        ("for i in coins","for owner in coins"), ("let amount","let i")].all fun (before,after) =>
  (ordered (shared.replace before after)).isNone
end Loop

namespace Indexed
-- Make arithmetic observable even without the real price calculation.
-- The same source accepts independently renamed declarations.
def testPool := {pool with balances := ⟨10,20,30⟩, coins := ⟨100,101,102⟩}
def quote : Price := fun _ _ _ _ _ _ received => some (received + 1, 2)
def edited (src : String) (args : List Nat) (s : Pool := testPool) : Flow (Result Pool) :=
  match (Source.tokenize (src.toUTF8.data.toList.map UInt8.toNat)).bind (parsePublic quote Checked.add Math.getD_mem Math.mint Math.burn) with
  | .ok ext => match ext.methods[6]? with
    | some m => m.admit s ⟨77,7,100⟩ args
    | none => .fail
  | .error _ => .fail

def trade := (shared.replace "external exchange(" "external convert(").replace "received" "credit"
def ok (flow : Flow (Result Pool)) (newBalances : Hence.DSL.ThreePool.Math.Triple) (target : Nat) : Bool :=
  match flow with
  | .call a ka =>
    a == ⟨100,Assets.transferFrom,[77,7,5]⟩ && match ka (.returned [1]) with
      | .call b kb =>
        b == ⟨target,Assets.transfer,[77,6]⟩ && match kb (.returned [1]) with
          | .done r => r.state == {testPool with balances := newBalances} && r.values == [] &&
              r.logs == [⟨Expected.swap,[77,0,5,1,6]⟩]
          | _ => false
      | _ => false
  | _ => false

#guard ok (edited trade [0,1,5,6]) ⟨15,12,30⟩ 101
#guard ok (edited (trade.replace " - admin" "") [0,1,5,6]) ⟨15,14,30⟩ 101
#guard ok (edited (trade.replace "pay(j, dy)" "pay(i, dy)") [0,1,5,6]) ⟨15,12,30⟩ 100
def slipped (src : String) (minimum : Nat) : Bool :=
  match edited src [0,1,5,minimum] with
  | .call _ k => match k (.returned [1]) with
    | .reason (.text message) => message == "Exchange resulted in fewer coins than expected"
    | _ => false
  | _ => false

def strict := trade.replace "dy >= minimum else \"Exchange" "dy > minimum else \"Exchange"
#guard ok (edited strict [0,1,5,5]) ⟨15,12,30⟩ 101
#guard slipped trade 7 && slipped strict 6 && slipped strict 7 && slipped strict (2^256-1)
#guard [[0,0,5,0],[3,1,5,0],[1,3,5,0],[2^256-1,1,5,0],[0,2^256-1,5,0]].all fun args =>
  match edited trade args with
  | .fail => true
  | _ => false

#guard [("require i != j",""), ("balances[j] =","balances[i] ="),
        ("i != j","i != dx"), ("collect(i, dx)","collect(dx, i)"),
        ("dy, admin","dy, dy"), ("dy, admin","dy, fee"),
        ("pay(j, dy)","pay(j, j)"), ("price(amp","price(dx, amp"),
        ("redeem(shares)","redeem(i)"), ("let (dy, feePaid)","let dy"),
        ("sender, i, dx","sender, dx, i"), ("sender, i, dx","sender i, dx"),
        ("adminFee)","unknownFee)"), ("charge(feePaid,","charge(i,")].all fun (before,after) =>
  shared.contains before && (ordered (shared.replace before after)).isNone
-- Nominal input is logged, while pricing and balance updates use the
-- amount actually collected for a coin that may charge a transfer fee.
def collected (after : Nat) : Flow (Result Pool) :=
  match edited trade [2,1,5,5] with
  | .call a ka =>
    if a != ⟨102,Assets.balanceOf,[7]⟩ then .fail else
    match ka (.returned [30]) with
    | .call b kb =>
      if b != ⟨102,Assets.transferFrom,[77,7,5]⟩ then .fail else
      match kb (.returned [1]) with
      | .call c kc => if c == a then kc (.returned [after]) else .fail
      | _ => .fail
    | _ => .fail
  | _ => .fail

#guard match collected 34 with
  | .call a k => a == ⟨101,Assets.transfer,[77,5]⟩ && match k (.returned [1]) with
    | .done r => r.state == {testPool with balances := ⟨10,13,34⟩} &&
        r.logs == [⟨Expected.swap,[77,2,5,1,5]⟩]
    | _ => false
  | _ => false
#guard match collected 29 with
  | .fail => true
  | _ => false

#guard (ordered (shared.replace "target" "int128")).isSome
#guard ["pay","minRampTime","killed"].all fun x =>
  (ordered (shared.replace "external exchange(" ("external " ++ x ++ "("))).isNone
#guard (ordered (shared.replace "external view A()" "
  external f(int128: UInt) {
    require killed == false
    redeem(int128)
    emit RemoveLiquidityOne(msg.sender, int128, int128)
  }
  external view A()")).isNone
end Indexed

-- Optional imports remain available for other modules.
def table : Projection.Blocks Pool := [("firstBlock",baseMethods.take 1),("rest",baseMethods.drop 1)]
def imported (blocks : Projection.Blocks Pool) (names : List String) : Option (List String) := do
  let tokens := names.flatMap (fun name => ["include", name]) ++ ["}"]
  let ext ← (Projection.resolve [] [] [] tokens (blocks := blocks)).toOption
  return ext.methods.map (·.header.name)
#guard imported table.reverse ["firstBlock","rest"] == some (baseMethods.map (·.header.name))
#guard imported table ["rest","firstBlock"] == some ((baseMethods.drop 1 ++ baseMethods.take 1).map (·.header.name))
#guard (imported (table ++ table) ["firstBlock","rest"]).isNone
#guard [["firstBlock"], ["firstBlock","rest","rest"], ["firstBlock","unknown"]].all fun names =>
  (imported table names).isNone
#guard (parse (cancel.replace "external release" "include withdrawals external release")).toOption.isNone

-- Shared declarations do not consume or increase the user extension budget.
def withViews (n : Nat) := parse ("contract ThreePool { checked lpRate(x: UInt) = x * 3 / 8 " ++
  String.join ((List.range n).map fun i => s!"external view read{i}() = killed ") ++ "}")
#guard (withViews 16).toOption.isSome && (withViews 17).toOption.isNone

-- Aliases must select the declared collection, element type and index bound.
def aliases := "contract ThreePool { checked lpRate(x: UInt) = x * 3 / 8
  external view asset(i: UInt@uint256) = coins[i]
  external view reserves(k: UInt) = balances[k]
}"

def getters := ((parse aliases).toOption.get (by decide +kernel)).methods

open scoped Fixed in
example : getters = api (s, _msg) {
  view asset(i : uint256) : address => do
    require (i < 3)
    return s.coins.get i
  view reserves(k : uint256) : uint256 => do
    require (k < 3)
    return s.balances.get k
} := rfl

def reads (m : Endpoint Pool) (i : Nat) (expected : Option Nat) : Bool :=
  let s := {pool with coins := ⟨11,12,13⟩, balances := ⟨101,102,103⟩}
  match m.body s ⟨77,7,100⟩ [i], expected with
  | .done r, some value => r.values == [value] && r.state == s && r.logs.isEmpty
  | .fail, none => true
  | _, _ => false

#guard match getters with
  | [asset,reserves] =>
    reads asset 0 (some 11) && reads asset 2 (some 13) &&
    reads reserves 0 (some 101) && reads reserves 2 (some 103) &&
    [3,2^256-1].all (fun i => reads asset i none && reads reserves i none)
  | _ => false

#guard ["asset(i: address) = coins[i]", "asset(i: UInt@uint8) = coins[i]",
        "asset(i: UInt) = coins[k]", "asset(i: UInt) = coins[0]",
        "asset(i: UInt) = coins[i] + 1", "asset(i: UInt, j: UInt) = coins[i]",
        "asset(i: UInt) = fee[i]", "asset(i: UInt) = unknown[i]",
        "asset(coins: UInt) = coins[coins]", "asset(owner: UInt) = coins[owner]",
        "asset() = coins", "asset() = balances"].all fun bad =>
  (parse (aliases.replace "asset(i: UInt@uint256) = coins[i]" bad)).toOption.isNone

-- The ordinary reset syntax cannot write a whole collection or an element.
#guard (parse (cancel.replace "feeDeadline" "balances")).toOption.isNone
#guard (parse ((cancel.replace "release()" "release(i: UInt)").replace
  "feeDeadline" "balances[i]")).toOption.isNone

-- The vector in this signature is one ABI argument and consumes three words.
namespace StaticArrays
def unitCost (s : Nat) (_ : DSL.Fixed.Context) (xs : Vector Nat 3) (up : Bool) : Flow Nat :=
  pure (xs[0] + xs[1]*2 + xs[2]*4 + if up then s else 0)
def parse (src : String) : Option (Endpoint Nat) := do
  let ts ← (Source.tokenize (src.toUTF8.data.toList.map UInt8.toNat)).toOption
  let some (m,[]) ← (Projection.LibraryView.parse?
    [⟨"cost",[.vector .uint 3,.scalar .bool],[],.uint,unitCost⟩] [] ts).toOption | none
  return m
def src := "view q(xs: UInt[3], up: bool) = cost(xs, up)"
def q := (parse src).get (by decide +kernel)
example : q = query "q" [.vector .uint 3,.scalar .bool] .uint unitCost := rfl
def run (data : List Nat) : Option (List Nat) := do
  let .done receipt := q.admit 9 ⟨1,2,3⟩ data | none
  return receipt.values
#guard run [1,2,3,1] == some [26] && run [1,2,3,0] == some [17]
#guard (run [1,2,1]).isNone && (run [1,2,3,2]).isNone
#guard (parse (src.replace "UInt" "UInt@uint256")).isSome
#guard ["UInt","UInt[2]","UInt[4]","UInt[0]","UInt[3][1]","bool[3]","Int@int128[3]",
  "UInt[99999999999999999999999999999]","UInt[n]","UInt[-3]"].all fun bad =>
  (parse (src.replace "UInt[3]" bad)).isNone
#guard q.header.canonical == "q(uint256[3],bool)"
#guard (parse (src.replace "xs, up" "up, xs")).isNone
-- The decoded tuple has exact arity. Extra calldata bytes are left out by the decoder.
#guard (run [1,2,3,1,9]).isNone
end StaticArrays

-- A library view can only consume its declared runtime inputs and typed
-- constant suffix. No implicit cast and no argument reordering.
namespace Forwarding
def scaled (n : Nat) (s : Nat) (_ : DSL.Fixed.Context) (x : Nat) : Flow Nat :=
  pure (s + n * x)

def read (src : String) : Option (Endpoint Nat) := do
  let tokens ← (Source.tokenize (src.toUTF8.data.toList.map UInt8.toNat)).toOption
  let ext ← (Projection.resolve [] [] [] tokens (library :=
    [⟨"scale",[.scalar .uint],[.scalar .uint],.uint,scaled⟩])).toOption
  let [row] := ext.methods | none
  return row

def call := "external view price(amount: UInt) = scale(amount, 3) }"
def returned (src : String) : Option (List Nat) := do
  let row ← read src
  let .done receipt := row.admit 7 ⟨1,2,3⟩ [12] | none
  return receipt.values
#guard returned call == some [43]
#guard returned (call.replace "3" "4") == some [55]
#guard returned (call.replace "UInt" "UInt@uint256") == some [43]
#guard (read (call.replace "UInt" "address")).isNone
#guard (read (call.replace "amount, 3" "3, amount")).isNone
#guard (read (call.replace "3" (toString (2^256 : Nat)))).isNone
#guard (read (call.replace "3" "true")).isNone
#guard (read (call.replace "3" "amount")).isNone
#guard (read (call.replace "amount" "scale")).isNone
#guard (read (call.replace "3" "3, 4")).isNone
#guard (read (call.replace ", 3" "")).isNone

def request := "view f(i: Int@int128, j: Int@int128, dx: UInt) = quote(i, j, dx, false)"
def parseQuote (src : String) : Option (Endpoint Pool) := do
  let ts ← (Source.tokenize (src.toUTF8.data.toList.map UInt8.toNat)).toOption
  let some (m,[]) ← (Projection.LibraryView.parse? pricing [] ts).toOption | none
  return m

#guard (parseQuote request).isSome
#guard (parseQuote (request.replace "Int@int128" "UInt")).isNone
#guard (parseQuote (request.replace "Int@int128" "Int")).isNone
#guard (parseQuote (request.replace "false" "0")).isNone
#guard (parseQuote (request.replace "i, j" "j, i")).isNone
#guard (parseQuote (request.replace "i, j" "i, i")).isNone
#guard (parseQuote (request.replace "j:" "i:")).isNone
#guard (parseQuote (request.replace "quote" "other")).isNone
end Forwarding

-- A second schema shares a fallible read between a view and an action.
namespace CheckedRead
def source := "external view next() = current() " ++
  "external publish() { require msg.sender == owner let v = current() reserve = v emit Updated(v) } }"
def parse (names : List String) : Option (List (Endpoint Nat)) := do
  let ts ← (Source.tokenize (source.toUTF8.data.toList.map UInt8.toNat)).toOption
  let schema : List (Projection Nat) :=
    [⟨"owner",.address,fun _ => (7 : Nat),none⟩,⟨"reserve",.uint,id,some fun _ n => n⟩]
  let reads := names.map fun name => (name,fun n (msg : DSL.Fixed.Context) => Checked.add n msg.time)
  let ext ← (Projection.resolve schema [] [⟨"Updated",[(.scalar .uint,false)]⟩] ts
    (policy := some ⟨[],Checked.add,reads⟩)).toOption
  return ext.methods
#guard match parse ["current"] with
  | some [getter,publisher] =>
    let ctx := ⟨7,1,2⟩
    match getter.admit 3 ctx [], publisher.admit 3 ctx [],
        getter.admit (2^256-1) ctx [], publisher.admit (2^256-1) ctx [] with
    | .done a, .done b, .fail, .fail =>
      a.values == [5] && b.state == 5 && b.logs.map Fixed.Log.values == [[5]]
    | _,_,_,_ => false
  | _ => false
#guard [[],["current","current"],["current","owner"]].all fun names => (parse names).isNone
end CheckedRead

-- A pending change is read atomically, including the arguments of the log.
namespace Proposal
def execute (name : String) (s : Pool) (sender time : Nat) (args : List Nat := [])
    (ms : List (Endpoint Pool) := baseMethods) : Option (Pool × List (String × List Nat)) := do
  let m ← ms.find? (·.header.name == name)
  match m.admit s ⟨sender,7,time⟩ args with
  | .done r => return (r.state,r.logs.map fun l => (l.event.name,l.values))
  | _ => none

def idle := {pool with ownerDeadline := 0, feeDeadline := 0}
def due := 100 + governance.adminDelay
def rates := {idle with feeDeadline := due, futureFee := 2, futureAdminFee := 3}
def transfer := {idle with ownerDeadline := due, futureOwner := 99}
#guard execute "commit_new_fee" idle 77 100 [2,3] == some (rates,[("CommitNewFee",[due,2,3])])
#guard execute "commit_new_fee" idle 78 100 [2,3] == none
#guard execute "commit_new_fee" rates 77 100 [4,5] == none
#guard execute "commit_new_fee" idle 77 100 [governance.maxFee+1,0] == none
#guard execute "commit_new_fee" idle 77 100 [0,governance.maxAdminFee+1] == none
#guard (execute "commit_new_fee" idle 77 100 [governance.maxFee,governance.maxAdminFee]).isSome
#guard execute "apply_new_fee" idle 77 due == none
#guard execute "apply_new_fee" rates 77 (due-1) == none
#guard execute "apply_new_fee" rates 77 due ==
  some ({rates with feeDeadline := 0, fee := 2, adminFee := 3},[("NewFee",[2,3])])
#guard execute "commit_transfer_ownership" idle 77 100 [99] ==
  some (transfer,[("CommitNewAdmin",[due,99])])
#guard execute "commit_transfer_ownership" idle 77 (2^256-governance.adminDelay) [99] == none
#guard (execute "commit_transfer_ownership" idle 77 (2^256-1-governance.adminDelay) [99]).isSome
#guard execute "apply_transfer_ownership" transfer 99 due == none
#guard execute "apply_transfer_ownership" transfer 77 due ==
  some ({transfer with ownerDeadline := 0, owner := 99},[("NewAdmin",[99])])
#guard ["owner = futureOwner owner = msg.sender", "owner = fee", "token = futureOwner",
        "owner = futureOwner + 1", "require owner == msg.sender"].all fun bad =>
  (ordered (shared.replace "owner = futureOwner" bad)).isNone
#guard ["NewAdmin(futureFee)", "NewAdmin(futureOwner, futureOwner)", "Unknown(futureOwner)"].all fun bad =>
  (ordered (shared.replace "NewAdmin(futureOwner)" bad)).isNone
-- A new declaration may read two fields that it also replaces. All right
-- sides and log arguments must see the same input record.
def swapRates := "external exchangeRates() { require msg.sender == owner " ++
  "fee = adminFee adminFee = fee emit NewFee(adminFee, fee) }"
def swapped : Option (Pool × List (String × List Nat)) := do
  let src := shared.replace "external view A()" (swapRates ++ " external view A()")
  let tokens ← (Source.tokenize (src.toUTF8.data.toList.map UInt8.toNat)).toOption
  let ext ← (publicFor tokens).toOption
  execute "exchangeRates" {idle with fee := 4, adminFee := 9} 77 100 [] ext.methods
#guard swapped == some ({idle with fee := 9, adminFee := 4},[("NewFee",[9,4])])
#guard (parse ("contract ThreePool { checked lpRate(x: UInt) = x * 3 / 8 " ++ swapRates ++ " }")).toOption.isNone

-- A ramp can be rescheduled in either direction at the inclusive change
-- limit. A stop must snapshot the interpolation before overwriting its inputs.
def active := {idle with initialA := 200, futureA := 100, futureTime := 2*day}
def ramp (target : Nat) (s : Pool := active) (now : Nat := day) (finish : Nat := 2*day) :=
  execute "ramp_A" s 77 now [target,finish]
def stop (s : Pool) (now : Nat := day) := execute "stop_ramp_A" s 77 now
#guard [15,150,1500].all fun target =>
  ramp target == some ({active with initialA := 150, futureA := target, initialTime := day},
    [("RampA",[150,target,day,2*day])])
#guard [0,14,1501].all fun target => (ramp target).isNone
#guard (ramp 150 active (day-1)).isNone && (ramp 150 active day (2*day-1)).isNone
#guard stop active == some
  ({active with initialA := 150, futureA := 150, initialTime := day, futureTime := day},
   [("StopRampA",[150,day])])
#guard (execute "ramp_A" active 78 day [150,2*day]).isNone &&
  (execute "stop_ramp_A" active 78 day).isNone
#guard (ramp 150 active (2^256-day) (2^256-1)).isNone
#guard (ramp 150 {active with initialTime := 2^256-day}).isNone
#guard (ramp 1000000 {active with futureTime := 0, futureA := 100000}).isNone
#guard (ramp 999999 {active with futureTime := 0, futureA := 100000}).isSome

-- Truncate the positive displacement before applying the direction.
def snapshot (s : Pool) (expected : Nat) : Bool := Id.run do
  let some query := baseMethods.find? (·.header.name == "A") | return false
  let .done value := query.admit s ⟨77,7,day⟩ [] | return false
  let some (frozen,logs) := stop s | return false
  return value.values == [expected] && frozen.initialA == expected && frozen.futureA == expected &&
    logs == [("StopRampA",[expected,day])]
#guard snapshot {active with initialA := 201} 151
#guard snapshot {active with initialA := 100, futureA := 201} 150

-- Only the ascending branch now overflows. The descending branch must
-- still run, and equality must choose the ascending branch.
def altered : Option (List (Endpoint Pool)) := do
  let src := shared.replace "current * maxAmpChange" ("current * " ++ toString (2^255 : Nat))
  let tokens ← (Source.tokenize (src.toUTF8.data.toList.map UInt8.toNat)).toOption
  return (← (publicFor tokens).toOption).methods
#guard match altered with
  | some ms =>
    execute "ramp_A" active 77 day [15,2*day] ms == ramp 15 &&
      (execute "ramp_A" active 77 day [150,2*day] ms).isNone
  | none => false

def overflow := {active with initialA := 2^256-1}
#guard (stop overflow).isNone && (ramp 150 overflow).isNone
#guard ["virtualPrice()", "currentAmp(1)", "currentAmp", "foo()"].all fun bad =>
  (ordered (shared.replace "let current = currentAmp()" ("let current = " ++ bad))).isNone
#guard ["current >= target", "current < target", "current > untilTime"].all fun bad =>
  (ordered (shared.replace "current > target" bad)).isNone
#guard (ordered (shared.replace "if current > target" "if current > target && target > 0")).isNone
#guard (ordered (shared.replace "let current = currentAmp()" "")).isNone
#guard (ordered (shared.replace "let current = currentAmp()" "let currentAmp = currentAmp()")).isNone
#guard (ordered (shared.replace "let current = currentAmp()"
  "let current = currentAmp() let tmp = currentAmp()")).isNone
end Proposal
end ThreePoolActions
