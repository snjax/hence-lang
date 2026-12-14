import FormalEVM.DSL.Ledger.Core
import FormalEVM.DSL.Json
import FormalEVM.EVM.Keccak

/- Candidate discovery is off-chain. The public obligation rechecks exact
   parsed bytes, selector uniqueness and mint price in the Lean kernel. -/
namespace FormalEVM.DSL.Ledger
open Lean

def Entry.selector (e : Entry) := EVM.methodID e.method.toSignature.canonical

private def describeMethod (e : Entry) : Json :=
  let (op,value) := match e.op with
    | .word n => ("word",[("literal",toJson n)])
    | .total => ("total",[])
    | .balance => ("balance",[])
    | .allowance => ("allowance",[])
    | .approve => ("approve",[])
    | .send => ("send",[])
    | .spend => ("spend",[])
  Json.mkObj ([("name",toJson e.name),("selector",toJson e.selector),
    ("length",toJson (4 + 32*e.method.inputs.length)),
    ("signature",toJson e.method.toSignature.canonical),("op",toJson op)] ++ value)

def describe (raw : List Nat) : String :=
  Json.compress (match parse raw with
  | .error message => Json.mkObj [("error",toJson message)]
  | .ok d =>
    if d.rows.length > 18 then Json.mkObj [("error","at most 18 methods in linear dispatch")]
    else if (d.rows.map Entry.selector).Nodup then
      Json.mkObj [("name",toJson d.name),("grant",toJson d.grant),
        ("bytes32Outputs",toJson d.bytes32Outputs),
        ("methods",toJson (d.rows.map describeMethod)),
        ("abi",abiJsonWith d.contract.abi d.program.output)]
    else Json.mkObj [("error","duplicate ABI selector")])

end FormalEVM.DSL.Ledger
