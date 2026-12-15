import FormalEVM.DSL.Exchange.Actions
import FormalEVM.DSL.Exchange.Trade.Model
import Lean.Data.Json

/- The same elaborator and continuation terms as the certificate. Only the
   guards before the first reserve read are lowered by this compiler pass. -/
open FormalEVM DSL Exchange Exchange.Full
open Lean (Json toJson)

private def splitTrade (e : Service.Entry) :
    Except String (List Service.Action × Service.Body) := do
  let .finish actions result := e.body | throw s!"unsupported branch in {e.name}"
  let some i := actions.findIdx? (· == Liquidity.Term.readReserve)
    | throw s!"missing reserve read in {e.name}"
  return (actions.take i, .finish (actions.drop i) result)

private def guardOp (a : Service.Action) : Except String (Option (String × Nat)) :=
  match a with
  -- A bound argument and sender are total after ABI decoding. A check of
  -- an arbitrary arithmetic expression could still revert.
  | .rule ⟨[], .check (.arg _)⟩ none | .rule ⟨[], .check .sender⟩ none => pure none
  | .rule ⟨[], .require c none⟩ none => match c with
    | .ne (.arg i) (.scalar "$self") => pure (some ("notSelf", i))
    | .ne (.arg i) (.addr 0) => pure (some ("nonzero", i))
    | .le (.scalar "$timestamp") (.arg i) => pure (some ("until", i))
    | .lt (.scalar "$timestamp") (.arg i) => pure (some ("after", i))
    | .lt (.lit 0) (.arg i) => pure (some ("positive", i))
    | .lt (.lit 0) (.scalar "$value") => pure (some ("value", 0))
    | _ => throw "unsupported trade condition"
  | _ => throw "unsupported action before reserve read"

private def direct (p : Service.Program) (o : Trade.Order) (path : String) :
    Except String Json := do
  let spec := Trade.Build.entry o
  let some e := p.method spec.name | throw s!"missing method {spec.name}"
  let (actions, settlement) ← splitTrade e
  unless e.inputs == spec.inputs && e.outputs == spec.outputs &&
      settlement == (← splitTrade spec).2 do
    throw s!"unsupported settlement in {e.name}"
  let guards ← actions.filterMapM guardOp
  return Json.mkObj [("name", toJson e.name), ("path", toJson path),
    ("recipient", toJson (e.inputs.findIdx? (· == .address))), ("guards", toJson guards)]

private def plan (raw : List Nat) : Except String Json := do
  let p ← Service.parse raw imports
  unless p.receive == some (Trade.Build.entry .receive).body do
    throw "unsupported receive path"
  let mut paths := #[]
  for eth in [true, false] do
    for side in [Exact.input, Exact.output] do
      for to in [none, some 0] do
        let order := if eth then Trade.Order.ether side 0 0 to else .token side 0 0 0 to
        let path := (if eth then "eth" else "token") ++ (if side == .input then "Input" else "Output")
        paths := paths.push (← direct p order path)
  return Json.mkObj [("abi", toJson p.canonical), ("direct", toJson paths),
    ("payable", toJson ((p.methods.filter (·.payable)).map (·.name)))]

def main : IO Unit := do
  let source ← (← IO.getStdin).readToEnd
  match plan (source.toUTF8.data.toList.map UInt8.toNat) with
  | .ok data => IO.println data.compress
  | .error reason => throw (IO.userError reason)
