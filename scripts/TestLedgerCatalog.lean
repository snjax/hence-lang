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

example : True := by
  fail_if_success have a : List (Leaf.Binding lp) := ledger_rows LP DSL.LP [name]
  fail_if_success have a : List (Leaf.Binding lp) := ledger_rows LP DSL.LP [approve]
  fail_if_success have a : List (Leaf.Binding curve.profile) :=
    ledger_rows CurveLP DSL.CurveLP [approve]
  fail_if_success have a := fresh.add (ledger_rows LP DSL.LP [balanceOf])
  fail_if_success have a : List (Leaf.Binding lp) := ledger_rows CurveLP DSL.CurveLP [transfer]
  fail_if_success have a : List (Leaf.Binding CurveLP.External.profile) :=
    ledger_rows CurveLP DSL.CurveLP [allowance]
  trivial

end TestLedgerCatalog
