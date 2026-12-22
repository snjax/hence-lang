import Hence.DSL.ThreePool.Contract

open Hence Hence.DSL Hence.DSL.Fixed Hence.DSL.ThreePool

namespace ThreePoolVectors

def src := include_str "../Hence/DSL/ThreePool/Public.hence"
def parse (text : String) :=
  (Source.tokenize (text.toUTF8.data.toList.map UInt8.toNat)).bind publicFor
def rejects (edit : String × String) : Bool :=
  let changed := src.replace edit.1 edit.2
  changed != src && (parse changed).toOption.isNone

-- Index values can only come from the enclosing traversal. The ABI, ordinary
-- scalar bindings, checked kernels and the event all agree on the vector shape.
#guard [("collect(i, amounts[i])","collect(amounts[i], i)"),
        ("collect(i, amounts[i])","collect(0, amounts[i])"),
        ("mint(balances, updated","mint(amp, updated"),
        ("let rate =", "let amounts ="), ("let amp =", "let balances ="),
        ("in coins", "in balances"), ("each i", "each owner"),
        ("net.fees", "net.invariant"), ("net.fees", "net.unknown"),
        ("UInt[3]", "UInt[2]"), ("minima: UInt[3]", "minima: UInt"),
        ("pay(i, n)", "pay(shares, n)"), ("pay(i, n)", "pay(i, minima)"),
        ("let remaining = balances - amounts","let remaining = balances - amounts[i]"),
        ("net.shares <=", "net.fees <="), ("balances = remaining", "coins = remaining"),
        ("pay(i, amounts[i])","pay(maximum, amounts[i])"),
        ("amounts[i] != 0", "amounts[i] == 0")].all rejects

#guard [("event AddLiquidity(indexed address", "event AddLiquidity(indexed UInt"),
        ("event RemoveLiquidity(indexed address, UInt[3]", "event RemoveLiquidity(indexed address, UInt[2]"),
        ("event TokenExchange", "event AddLiquidity")].all rejects
#guard match parse (src.replace "event AddLiquidity(indexed address" "event AddLiquidity(address") with
  | .ok ext => ext.events != Events.builtins &&
    (ext.events.find? (·.name == "AddLiquidity")).any fun e =>
      e.inputs.head? == some (.scalar .address,false)
  | _ => false

def expectedImbalance : Fixed.Event :=
  ⟨"RemoveLiquidityImbalance",[(.scalar .address,true),(.vector .uint 3,false),(.vector .uint 3,false),(.scalar .uint,false),(.scalar .uint,false)]⟩
def expectedWithdraw : Fixed.Event :=
  ⟨"RemoveLiquidity",[(.scalar .address,true),(.vector .uint 3,false),(.vector .uint 3,false),(.scalar .uint,false)]⟩
def expectedDeposit : Fixed.Event :=
  ⟨"AddLiquidity",[(.scalar .address,true),(.vector .uint 3,false),(.vector .uint 3,false),(.scalar .uint,false),(.scalar .uint,false)]⟩
def q : Nat := 10^12
def pool : Pool :=
  {owner := 77, coins := ⟨10,11,12⟩, token := 13, fee := 0,
   adminFee := 0, initialA := 100, futureA := 100, killDeadline := 0}
def funded := {pool with balances := ⟨10*q,10,10⟩}

def run (name : String) (args : List Nat) (s := funded) (rows := baseMethods) : Flow (Result Pool) :=
  match rows.find? (·.header.name == name) with
  | some m => m.admit s ⟨77,7,100⟩ args
  | none => .fail

-- Require the entire call script, including order, target, arguments and replies.
abbrev Step := Nat × Header × List Nat × List Nat
abbrev Script := List Step
def replay : Flow (Result Pool) → Script → Option (Flow (Result Pool))
  | .call req k, (target,method,args,reply) :: tail => do
    guard (req.target == target && req.method == method && req.args == args)
    replay (k (.returned reply)) tail
  | f, [] => some f
  | _, _ => none

def passed (s : Pool) (e : Fixed.Event) (xs : List Nat) : Option (Flow (Result Pool)) → Bool
  | some (.done r) => r.state == s && r.values.isEmpty && r.logs == [⟨e,xs⟩]
  | _ => false

def fails : Option (Flow (Result Pool)) → Bool
  | some .fail => true
  | _ => false

def rejected (reason : String) : Option (Flow (Result Pool)) → Bool
  | some (.reason (.text text)) => reason == text
  | _ => false

def supply (n : Nat) : Step := (13, Assets.totalSupply, [], [n])
def send (i n : Nat) : Step := (i, Assets.transfer, [77,n], [])
def collect (i n : Nat) : Step := (i, Assets.transferFrom, [77,7,n], [1])
def read (n : Nat) : Step := (12, Assets.balanceOf, [7], [n])
def redeem (n : Nat) : Step := (13, Assets.redeem, [77,n], [1])
def issue (n : Nat) : Step := (13, Assets.issue, [77,n], [1])

-- The last transfer requests two units but credits only one. The event records
-- the requested amounts while the mint and committed balances use the credit.
def start := [supply 0, collect 10 q, collect 11 1, read 50, collect 12 2, read 51]
def deposit (minimum : Nat) := run "add_liquidity" [q,1,2,minimum] pool
#guard passed {pool with balances := ⟨q,1,1⟩} expectedDeposit [77,q,1,2,0,0,0,3*q,3*q]
  (replay (deposit (3*q)) (start ++ [issue (3*q)]))
#guard rejected "Slippage screwed you" (replay (deposit (3*q+1)) start)
#guard fails (replay (run "add_liquidity" [0,1,1,0] pool) [supply 0])
#guard fails (replay (run "add_liquidity" [q,1,2,0] {pool with killed := true}) [])
#guard fails (replay (deposit 0) (start.dropLast ++ [read 49]))

def payout := [supply (30*q), send 10 q, send 11 1, send 12 1, redeem (3*q)]
def takeThree (rows := baseMethods) := run "remove_liquidity" [3*q,q,1,1] funded rows
#guard passed {funded with balances := ⟨9*q,9,9⟩} expectedWithdraw [77,q,1,1,0,0,0,27*q]
  (replay (takeThree) payout)
#guard rejected "Withdrawal resulted in fewer coins than expected"
  (replay (run "remove_liquidity" [3*q,q,2,1]) [supply (30*q),send 10 q])
#guard fails (replay (takeThree) [supply 0])
#guard fails (replay (takeThree) [supply (30*q),(10,Assets.transfer,[77,q],[0])])

-- The burn rounds up, precedes the payments and skips exactly the zero legs.
def exit := run "remove_liquidity_imbalance" [q,1,1,3*q+1]
#guard passed {funded with balances := ⟨9*q,9,9⟩} expectedImbalance [77,q,1,1,0,0,0,27*q,27*q-1]
  (replay exit [supply (30*q), redeem (3*q+1),send 10 q,send 11 1,send 12 1])
#guard rejected "Slippage screwed you"
  (replay (run "remove_liquidity_imbalance" [q,1,1,3*q]) [supply (30*q)])
#guard match Math.burn funded.balances ⟨0,1,0⟩ 100 0 0 (30*q) with
  | none => false
  | some net => passed {funded with balances := ⟨10*q,9,10⟩} expectedImbalance
      [77,0,1,0,0,0,0,net.invariant,30*q-net.shares]
      (replay (run "remove_liquidity_imbalance" [0,1,0,net.shares])
        [supply (30*q),redeem net.shares,send 11 1])

-- Edits to the source must change the emitted event, amount and final state.
#guard match parse (src.replace "amounts, zeros, total" "amounts, amounts, total") with
  | .ok ext => passed {funded with balances := ⟨9*q,9,9⟩} expectedWithdraw [77,q,1,1,q,1,1,27*q]
      (replay (takeThree ext.methods) payout)
  | _ => false
#guard match parse (src.replace "pay(i, n)" "pay(i, shares)") with
  | .ok ext => passed {funded with balances := ⟨9*q,9,9⟩} expectedWithdraw [77,q,1,1,0,0,0,27*q]
      (replay (takeThree ext.methods) [supply (30*q),send 10 (3*q),send 11 (3*q),send 12 (3*q),redeem (3*q)])
  | _ => false
#guard match parse (src.replace "balances = remaining" "balances = amounts") with
  | .ok ext => passed {funded with balances := ⟨q,1,1⟩} expectedWithdraw [77,q,1,1,0,0,0,27*q]
      (replay (takeThree ext.methods) payout)
  | _ => false

end ThreePoolVectors

-- A different carrier, width and operation table use the same interpreter.
namespace OtherVector
open Hence.DSL.Fixed
def library : VectorAction.Library (Nat × Nat) where
  width := 2
  V := Nat × Nat
  R := Unit
  domain := "rows"
  column := "entries"
  get := id
  put := fun _ xs => xs
  atIndex := fun p i => if i == 0 then p.1 else p.2
  decode := fun v => (v[0],v[1])
  encode := fun p => [p.1,p.2]
  zero := (0,0)
  subtract := fun a b => do return (← Checked.sub a.1 b.1, ← Checked.sub a.2 b.2)
  gather := fun f => do return (← f 0,← f 1)
  visit := fun f => do f 0; f 1
  ops := []

def accepted : Fixed.Event :=
  ⟨"Changed",[(.scalar .address,true),(.vector .uint 2,false),(.scalar .uint,false)]⟩
def text := "external update(changes: UInt@uint256[2], delta: UInt) {
  let result = each pos in rows {
    let base = entries[pos] - changes[pos]
    return base + delta
  }
  entries = result
  emit Changed(msg.sender, result, delta)
} }"
def exampleRows (source : String) : Option (Endpoint (Nat × Nat)) := do
  let tokens ← (Source.tokenize (source.toUTF8.data.toList.map UInt8.toNat)).toOption
  let methods ← (Projection.resolve [] [] [accepted] tokens
    (policy := some ⟨[],Checked.add,[]⟩) (vectors := some library)).toOption
  methods.methods.head?

#guard match exampleRows text with
  | none => false
  | some m =>
    let run := m.admit (5,8) ⟨77,7,100⟩
    (match run [5,2,1] with
      | .done r => r.state == (1,7) && r.logs == [⟨accepted,[77,1,7,1]⟩]
      | _ => false) &&
    (match run [6,0,1] with | .fail => true | _ => false) &&
    (match run [0,0,2^256-1] with | .fail => true | _ => false)

-- One terminal statement and ten zero tests cost 2047 nodes in the
-- expanded term. One more ordinary statement is allowed, two are not.
def chain (prefixName : String) (n : Nat) :=
  String.join ((List.range n).map fun i =>
    "let " ++ prefixName ++ toString i ++ " = if delta == 0 then 0 else delta + delta ")
def linear := "require delta <= delta "
def nested := "let vs = each pos in rows { " ++ chain "a" 9 ++
  "return changes[pos] } " ++ chain "b" 9
def ts (block : String) : Source.Tokens :=
  let action := "external update(changes: UInt[2], delta: UInt) { " ++ block ++
    " entries = changes emit Changed(msg.sender, changes, delta) } }"
  (Source.tokenize (action.toUTF8.data.toList.map UInt8.toNat)).toOption.getD []

set_option maxRecDepth 8192
-- Always elaborate through the same normalizer as the actual methods.
def t0 : Source.Tokens := by_elab return Lean.toExpr (ts (linear ++ chain "a" 10))
def r0 := local_endpoints% ((Projection.resolve [] [] [accepted] t0
   (policy := some ⟨[],Checked.add,[]⟩) (vectors := some library)).toOption.get (by rfl)).methods

def t1 : Source.Tokens := by_elab return Lean.toExpr (ts (linear ++ linear ++ chain "a" 10))
/-- error: vector action expands to 2049 continuations (limit 2048) -/
#guard_msgs in
def r1 := local_endpoints% ((Projection.resolve [] [] [accepted] t1
   (policy := some ⟨[],Checked.add,[]⟩) (vectors := some library)).toOption.get (by rfl)).methods

-- Each symbolic traversal can itself be unrolled by the library.
def t2 : Source.Tokens := by_elab return Lean.toExpr (ts nested)
/-- error: vector action expands to 3073 continuations (limit 2048) -/
#guard_msgs in
def r2 := local_endpoints% ((Projection.resolve [] [] [accepted] t2
   (policy := some ⟨[],Checked.add,[]⟩) (vectors := some library)).toOption.get (by rfl)).methods

-- This sequence would have 262143 continuation nodes even without
-- unrolling a traversal. It must be rejected while still shared.
def t3 : Source.Tokens := by_elab return Lean.toExpr (ts (chain "a" 17))
/-- error: vector action expands to 262143 continuations (limit 2048) -/
#guard_msgs in
def r3 := local_endpoints% ((Projection.resolve [] [] [accepted] t3
   (policy := some ⟨[],Checked.add,[]⟩) (vectors := some library)).toOption.get (by rfl)).methods

end OtherVector
