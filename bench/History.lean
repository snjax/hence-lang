import Hence.DSL.ThreePool.Contract
import Hence.DSL.Fixed.Json
import Hence.DSL.CurveLP.Source
import Hence.DSL.Exchange.Full
import Hence.DSL.Service.Json
import Hence.DSL.Exchange.Source
import Hence.DSL.Source.Json
import Hence.DSL.Examples.Token
import Hence.DSL.Examples.V1
import Hence.DSL.Examples.Liquidity
import Hence.DSL.Examples.Stable
import Hence.DSL.Json
import Hence.EVM.Keccak

open Hence.DSL Hence.EVM Lean

def boundedJson (p : Bounded.Program) : Json :=
  let ctor := p.constructor.abi
  let args := ctor.inputs.map fun t => Json.mkObj [("name",""),("type",toJson t.abi)]
  let creation := Json.mkObj [("type","constructor"),("inputs",toJson args),
    ("stateMutability","nonpayable")]
  match abiJson p.abi with
  | .arr entries => .arr (entries.push creation)
  | _ => .null

/-- Export ABI from the actual contract declarations. Hash canonical ABI strings
    and binary artifacts using the same Keccak definition as the certificates. -/
def main (args : List String) : IO Unit := do
  let contracts := [Examples.V1, Examples.Liquidity, Examples.Stable, Examples.Token]
  let abi := Json.mkObj ((contracts.map fun c => (c.name, abiJson c.abi)) ++
    [("ThreePool",ThreePool.abi.json),("CurveLP",boundedJson CurveLP.program),("LP",LP.program.abiJson),("ExchangeSpec",Exchange.program.abiJson),
     ("Market",Exchange.Full.program.abiJson)])
  let mut digests := #[]
  for arg in args do
    let bs ← if arg.startsWith "@" then IO.FS.readBinFile (arg.drop 1).toString else pure arg.toUTF8
    digests := digests.push (keccak bs.toList)
  IO.println (Json.mkObj [("abi", abi), ("digests", toJson digests)]).compress
