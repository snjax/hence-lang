import Hence.Core.Spec.Constants
import Hence.Core.Spec.Import

/-! Which tables keep the values of the constructor, read off three sources. Run by `test_spec.py`. -/
open Lean Hence.Core

/-- All tables of the source, and those that only the constructor writes. -/
def constants (source : String) : IO (List String × List String) := do
  match Spec.Import.parseFiles (← Spec.Import.readFiles source) with
  | .error (name,line,why) => throw (.userError s!"{name}: line {line}: {why}")
  | .ok (p,_) => return (p.tables.map (·.name),(p.tables.map (·.name)).filter p.fixed)
/-- info: (["token", "reserve", "accrued", "amplification", "fee", "adminShare"],
  ["token", "amplification", "fee", "adminShare"]) -/
#guard_msgs (info, whitespace := lax) in
#eval constants "examples/core/Exchange.hence"

/-- info: (["tokenName", "tokenSymbol", "issuer", "precision", "shares", "Provider.units", "limit"], ["precision"]) -/
#guard_msgs (info, whitespace := lax) in
#eval constants "examples/core/CurveLP.hence"

/-- info: (["stock", "cash"], []) -/
#guard_msgs (info, whitespace := lax) in
#eval constants "tests/core/small/PaidShares.hence"
