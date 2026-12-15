import FormalEVM.DSL.Exchange
import FormalEVM.DSL.Service.Route
import FormalEVM.EVM.Keccak
import Lean.Data.Json

namespace FormalEVM.IR.Auto.MarketSurface

open DSL Exchange
open Lean (Json toJson)

private def variants : List (Direction × Exact) :=
  [(.ethToToken, .input), (.ethToToken, .output), (.tokenToEth, .input), (.tokenToEth, .output)]

/-- The router determines declaration order and static calldata widths. Only the
    public name is free in a quote. Match its entire elaborated body, including
    the reserve read, bounds, arithmetic, rounding and result. -/
def service (p : Service.Program) : Except String Json := do
  let mut tags := []
  let mut rows := #[]
  for (ep, i) in p.endpoints.zipIdx do
    let tag := EVM.methodID ep.canonical
    if tags.contains tag then throw s!"duplicate selector for {ep.canonical}"
    tags := tag :: tags
    rows := rows.push [("index", toJson i), ("name", toJson ep.name),
      ("canonical", toJson ep.canonical), ("tag", toJson tag),
      ("size", toJson (4 + 32 * ep.types.length))]
  let mut seen := []
  let mut quotes := #[]
  -- Service.Program.endpoints starts with the base contract's methods.
  for m in p.base.contract.methods, fields in rows do
    match variants.filter (fun (d, e) => m == { quote d e with name := m.name }) with
    | [] => continue
    | [(d, e)] =>
      let direction := if d == .ethToToken then "ethToToken" else "tokenToEth"
      let exact := if e == .input then "input" else "output"
      if seen.contains (d, e) then throw s!"duplicate quote {direction} {exact}"
      seen := (d, e) :: seen
      quotes := quotes.push (Json.mkObj <|
        ("direction", toJson direction) :: ("exact", toJson exact) :: fields)
    | _ => throw s!"ambiguous quote {m.name}"
  unless seen.length == variants.length do throw "expected all four exchange quotes"
  return Json.mkObj [("abi", .arr (rows.map Json.mkObj)), ("quotes", .arr quotes),
    ("balanceOf", toJson (EVM.methodID query.method.canonical))]

def exchange (p : Source.Program) : Except String Json := service {base := p}

end FormalEVM.IR.Auto.MarketSurface
