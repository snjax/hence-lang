import Hence.DSL.Exchange
import Hence.DSL.Service.Route
import Hence.EVM.Keccak
import Lean.Data.Json

namespace Hence.IR.Auto.MarketSurface

open DSL Exchange
open Lean (Json toJson)

-- A batch shares only full Keccak digests. The DSL, dispatch checks, event
-- indexing and generated rows are derived afresh for each source.
abbrev Export := StateT (Std.HashMap String Nat) (Except String)

def digest (canonical : String) : Export Nat := do
  if let some n := (← get)[canonical]? then return n
  let n := EVM.keccak canonical.toUTF8.toList
  modify (·.insert canonical n)
  return n

def methodID (canonical : String) : Export Nat := do
  return (← digest canonical) >>> 224

private def variants : List (Direction × Exact) :=
  [(.ethToToken, .input), (.ethToToken, .output), (.tokenToEth, .input), (.tokenToEth, .output)]

/-- The router determines declaration order and static calldata widths. Only the
    public name is free in a quote. Match its entire elaborated body, including
    the reserve read, bounds, arithmetic, rounding and result. -/
def serviceM (p : Service.Program) : Export Json := do
  let mut tags := []
  let mut rows := #[]
  for (ep, i) in p.endpoints.zipIdx do
    let tag ← methodID ep.canonical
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
    ("swapFee", Json.mkObj [("net", toJson swapNet), ("scale", toJson swapScale)]),
    ("balanceOf", toJson (← methodID query.method.canonical))]

def service (p : Service.Program) : Except String Json := (serviceM p).run' {}

def exchange (p : Source.Program) : Except String Json := service {base := p}

end Hence.IR.Auto.MarketSurface
