import FormalEVM.DSL.TokenSource
import Lean.Data.Json

open FormalEVM.DSL Lean

/-- Propose code generation parameters only. The certificate later checks that
    the full input denotes the proposed model, inside the Lean kernel. -/
def main : IO Unit := do
  let source ← (← IO.getStdin).readToEnd
  match (TokenSource.parse (source.toUTF8.data.toList.map UInt8.toNat)).bind TokenSource.profile with
  | .error reason => throw (IO.userError reason)
  | .ok p => IO.println (Json.mkObj [
      ("contract",toJson p.contract), ("name",toJson p.label), ("symbol",toJson p.ticker),
      ("decimals",toJson p.places), ("supply",toJson p.supply)]).compress
