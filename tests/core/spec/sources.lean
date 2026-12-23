import Lean
import Hence.Core.Spec.Export
import Hence.Core.Spec.Import

/-! Prints the specification of each source for `test_claims.py`. No prover takes part. -/
open Lean Elab Command Hence.Core

elab "read " file:str : command => do
  match Spec.Import.parseFiles (← Spec.Import.readFiles file.getString) with
  | .error (name,line,why) => logInfo m!"refused {name}: line {line}: {why}"
  | .ok (p,_) => logInfo m!"spec {p.json.compress}"
