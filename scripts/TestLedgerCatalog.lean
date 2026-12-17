import FormalEVM.LP.Catalog
import FormalEVM.CurveLP.Catalog

/-! Both providers use the same generator and different storage-level proofs.
Regenerate the rows in different orders, both from scratch and incrementally. -/
namespace TestLedgerCatalog
open FormalEVM IR.Auto.Batch
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

private def lp := LP.External.plain
private def curve := CurveLP.External.core.atScope Leaf.Ledger.pairs
private def fresh := lp.catalog (fun _ _ _ _ h same => ⟨h.1,h.2.same same⟩)
  (ledger_rows LP DSL.LP [balanceOf,decimals])
private def more := fresh.add (ledger_rows LP DSL.LP [transfer,totalSupply,allowance])
private def standalone := curve.profile.catalog curve.stable
  (ledger_rows CurveLP DSL.CurveLP [allowance,totalSupply,transfer,balanceOf])

#guard LP.code != CurveLP.code
#guard more.profile.code == LP.code
#guard standalone.profile.code == CurveLP.code
#guard fresh.entries.map (·.name) == ["balanceOf","decimals"]
#guard more.entries.map (·.name) == ["balanceOf","decimals","transfer","totalSupply","allowance"]
#guard more.entries.all fun row => LP.External.catalog.entries.contains row
#guard standalone.entries.all fun row => LP.External.catalog.entries.contains row
#guard standalone.entries.all fun row => CurveLP.External.catalog.entries.contains row

-- The ordinary source uses bytes32, the bounded source returns dynamic
-- strings. The scalar catalog must not silently reinterpret either as uint.
#guard Leaf.Ledger.Published.lookup DSL.LP.program "name" == none
#guard Leaf.Ledger.Published.lookup DSL.CurveLP.program "name" == none

-- Dynamic ABI encoding includes an offset and the length and pads only
-- the final word. Zero, 32 and 64 bytes must not grow an extra word.
private def wireOK (bs : EVM.Bytes) :=
  Leaf.stringBytes bs == EVM.write 32 32 ++ EVM.write 32 bs.length ++
    bs ++ List.replicate ((32 - bs.length%32)%32) 0
#guard [0,1,31,32,33,63,64].all fun n =>
  wireOK ((List.range n).map fun i => (255-i).toUInt8) && wireOK (List.replicate n 0)

example : True := by
  fail_if_success have a : List (Leaf.Special lp) := bytes32_rows LP DSL.LP [decimals]
  fail_if_success have a : Leaf.Special curve.profile :=
    bounded_view CurveLP DSL.CurveLP name packed [symbol,name] using [FormalEVM.CurveLP.ReadBlocks]
  fail_if_success have a : Leaf.Special curve.profile :=
    bounded_view CurveLP DSL.CurveLP name packed [name,name] using [FormalEVM.CurveLP.ReadBlocks]
  fail_if_success have a : List (Leaf.Binding lp) := ledger_rows LP DSL.LP [name]
  fail_if_success have a : List (Leaf.Binding lp) := ledger_rows LP DSL.LP [approve]
  fail_if_success have a : List (Leaf.Binding curve.profile) :=
    ledger_rows CurveLP DSL.CurveLP [approve]
  fail_if_success have a := fresh.add (ledger_rows LP DSL.LP [balanceOf])
  fail_if_success have a : List (Leaf.Binding lp) := ledger_rows CurveLP DSL.CurveLP [transfer]
  fail_if_success have a : List (Leaf.Binding CurveLP.External.profile) :=
    ledger_rows CurveLP DSL.CurveLP [allowance]
  trivial

open Leaf.Ledger

private def call (sender : World.Address) (sig : String) (args : List Nat) : World.Frame :=
  ⟨303,303,sender,0,EVM.write 4 (EVM.methodID sig) ++ args.flatMap (EVM.write 32),200000,false⟩

private def grant := call 101 "approve(address,uint256)" [202,5]
private def delegated := call 202 "transferFrom(address,address,uint256)" [101,103,4]
private def readPair := call 333 "allowance(address,address)" [101,202]
private def outside := {grant with sender := 103}
private def dirty := call 101 "approve(address,uint256)" [2^160,5]
private def keys := collect 303 [grant,readPair,delegated,{outside with owner := 304},dirty]
#guard keys == [(101,202)]
#guard !PairScope.check (fun _ => 0) [(101,202),(102,202)]

private def d : Domain := ⟨keys,by native_decide⟩
private def plain := LP.External.withKeys d
private def wrapper := CurveLP.External.withKeys d
#guard LP.External.catalog.entries.length == 7 && CurveLP.External.catalog.entries.length == 11
#guard plain.entries.length == 9 && wrapper.entries.length == 13
#guard Token.all.all fun m => plain.entries.any (·.canonical == (LP.method m).toSignature.canonical)
#guard (CurveLP.all.filter (· != .set_name)).all fun m =>
  wrapper.entries.any (·.canonical == (CurveLP.method m).canonical)
#guard !wrapper.covers 303 [call 101 "set_name(string,string)" [64,96,0,0]]
#guard wrapper.covers 303 [call 101 "set_minter(address)" [202],call 101 "minter()" [],
  call 101 "name()" [],call 101 "symbol()" [],call 101 "decimals()" []]
#guard plain.covers 303 [grant,readPair,delegated]
#guard plain.covers 303 [call 202 "transferFrom(address,address,uint256)" [101,404,913]]
#guard !plain.covers 303 [{delegated with sender := 103}]
#guard !plain.covers 303 [outside]
#guard wrapper.covers 303 [grant,{grant with readOnly := true},readPair,{grant with gas := 0}]
#guard !wrapper.covers 303 [dirty]
#guard !wrapper.covers 303 [outside]
#guard !wrapper.covers 303 [call 202 "allowance(address,address)" [202,101]]
#guard wrapper.covers 303 [delegated]
#guard !wrapper.covers 303 [{delegated with sender := 103}]
#guard !wrapper.covers 303 [call 101 "increaseAllowance(address,uint256)" [202,1]]

-- The domain proof alone cannot authorize a setter without the corresponding
-- visit filter. Nor may a row be rebound to a different scope.
example : True := by
  fail_if_success have x : List (Leaf.Binding (LP.External.profile.atScope d.live)) :=
    ledger_rows LP DSL.LP [approve] within d
  fail_if_success have x : List (Leaf.Binding (LP.External.profile.atScope d.live) d.permit) :=
    ledger_rows LP DSL.LP [transferFrom]
  fail_if_success have x : List (Leaf.Binding lp d.permit) :=
    ledger_rows LP DSL.LP [approve] within d
  trivial

end TestLedgerCatalog
