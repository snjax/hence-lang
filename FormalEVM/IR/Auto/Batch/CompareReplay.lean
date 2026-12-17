import FormalEVM.IR.Auto.Batch.ValueReplay

/-! Compare finite histories after checking each independently with
`ValueReplay.firstFailure` against its own images and the same initial balances.
No assertion about calls outside these histories or equality of hidden state. -/
namespace FormalEVM.IR.Auto.Batch.CompareReplay
open ValueReplay

structure Totals where
  count : Nat
  candidate : Nat
  reference : Nat
  deriving DecidableEq, Repr

structure Report where
  deploy : Totals
  calls : Totals
  /-- One-based indices of more expensive receipts in the matching prefix. -/
  regressions : List Nat
  /-- One-based indices of mismatched observations throughout the histories. -/
  differences : List Nat
  deriving DecidableEq, Repr

private def Totals.add (gas : Totals) (x y : Transaction) : Totals :=
  ⟨gas.count + 1, gas.candidate + x.used, gas.reference + y.used⟩

private def sameRequest (x y : Transaction) : Bool :=
  x.deploy == y.deploy && x.sender == y.sender && x.target == y.target &&
  x.input == y.input && x.value == y.value && x.limit == y.limit && x.now == y.now &&
  x.access == y.access

/-- Preserve the order of all entered calls, including those under a revert.
    Each replay checks child gas separately. Forwarded gas may differ. -/
private def observe (c : Child) : Nat × ProjectReplay.Child :=
  (c.depth, ⟨c.kind, c.sender, c.target, c.input, c.result⟩)

private def sameOutcome (x y : Transaction) : Bool :=
  -- Successful CREATE returns each implementation's own checked runtime.
  let result := if x.deploy.isSome then x.result.success && y.result.success
                else x.result == y.result
  result && x.logs == y.logs && x.children.map observe == y.children.map observe

/-- Compare signed ETH changes by cross addition in Nat. Remove just this
    transaction's fee, including on revert. Each chain has its own price.
    Check complete account coverage independently of list ordering. -/
private def sameTransfers (accounts : List World.Address) (beforeX beforeY : Balances)
    (x y : Transaction) : Option Bool := Id.run do
  if x.balances.length != accounts.length || y.balances.length != accounts.length ||
      !accounts.contains x.sender || !accounts.contains x.target then return none
  let mut equal := true
  for a in accounts do
    let some x₀ := beforeX.lookup a | return none
    let some y₀ := beforeY.lookup a | return none
    let some x₁ := x.balances.lookup a | return none
    let some y₁ := y.balances.lookup a | return none
    let feeX := if a == x.sender then x.used * x.price else 0
    let feeY := if a == y.sender then y.used * y.price else 0
    if x₁ + feeX + y₀ != y₁ + feeY + x₀ then equal := false
  return some equal

/-- Require exactly aligned requests and account sets throughout, or return
    `none`. Count all comparable receipts, including matching reverts, up to
    the first difference. A later matching response could have been produced
    from a divergent state, so keep inspecting it but exclude its gas. -/
def summarize (initial : Balances) (candidate reference : List Transaction) : Option Report :=
    Id.run do
  let accounts := initial.map Prod.fst
  if accounts.eraseDups.length != accounts.length || candidate.length != reference.length then
    return none
  let mut beforeX := initial
  let mut beforeY := initial
  let mut deploy : Totals := ⟨0,0,0⟩
  let mut calls : Totals := ⟨0,0,0⟩
  let mut regressions := []
  let mut differences := []
  let mut i := 0
  for x in candidate, y in reference do
    i := i + 1
    if !sameRequest x y then return none
    let some transfers := sameTransfers accounts beforeX beforeY x y | return none
    if !transfers || !sameOutcome x y then
      differences := i :: differences
    else if differences.isEmpty then
      if x.deploy.isSome then deploy := deploy.add x y
      else calls := calls.add x y
      if x.used > y.used then regressions := i :: regressions
    beforeX := x.balances
    beforeY := y.balances
  return some ⟨deploy, calls, regressions.reverse, differences.reverse⟩

end FormalEVM.IR.Auto.Batch.CompareReplay
