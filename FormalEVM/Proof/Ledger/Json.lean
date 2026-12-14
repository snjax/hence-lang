import FormalEVM.DSL.Ledger.Core
import FormalEVM.DSL.Json
import FormalEVM.EVM.Keccak

/- Candidate discovery is off-chain. The public obligation rechecks exact
   parsed bytes, selector uniqueness and mint price in the Lean kernel. -/
namespace FormalEVM.DSL.Ledger
open Lean

def Entry.selector (e : Entry) := EVM.methodID e.method.toSignature.canonical

private def binary : Calc → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"

private def formula : Term → Json
  | .lit n => .arr #[toJson "lit",toJson n]
  | .shares => .arr #[toJson "shares"]
  | .units pair => .arr #[toJson "units",toJson pair]
  | .combine op a b => .arr #[toJson (binary op),formula a,formula b]

private def portion : Portion → Json
  | .amount => .arr #[toJson "amount"]
  | .rest x => .arr #[toJson "rest",portion x]
  | .fraction x k d => .arr #[toJson "fraction",portion x,toJson k,toJson d]

private def operand : Operand → Json
  | .arg i => .arr #[toJson "arg", toJson i]
  | .addr n => .arr #[toJson "addr", toJson n]
  | .lit n => .arr #[toJson "lit", toJson n]
  | .sender => .arr #[toJson "sender"]

private def condition (g : Condition) : Json :=
  let op := match g.cmp with
    | .le => "le" | .lt => "lt" | .eq => "eq" | .ne => "ne"
  .arr #[toJson op, operand g.left, operand g.right]

private def describeMethod (e : Entry) : Json :=
  let (op,value) := match e.op with
    | .split t => ("split",[("expr",portion t)])
    | .formula pair term => ("formula",[("pair",toJson pair),("expr",formula term)])
    | .word n => ("word",[("literal",toJson n)])
    | .total => ("total",[])
    | .balance => ("balance",[])
    | .allowance => ("allowance",[])
    | .approve => ("approve",[])
    | .send => ("send",[])
    | .spend => ("spend",[])
  let checks := if e.conditions.isEmpty then []
    else [("conditions",toJson (e.conditions.map condition))]
  Json.mkObj ([("name",toJson e.name),("selector",toJson e.selector),
    ("length",toJson (4 + 32*e.method.inputs.length)),
    ("signature",toJson e.method.toSignature.canonical),("op",toJson op)] ++ value ++ checks)

def describe (raw : List Nat) : String :=
  Json.compress (match parse raw with
  | .error message => Json.mkObj [("error",toJson message)]
  | .ok d =>
    if d.rows.length > 18 then Json.mkObj [("error","at most 18 methods in linear dispatch")]
    else if d.rows.any (fun m => decide (396 < 22 * d.rows.length + 31 * m.conditions.length)) then
      Json.mkObj [("error","too many conditions for the 512 gas entry budget")]
    else if (d.rows.map Entry.selector).Nodup then
      Json.mkObj [("name",toJson d.name),("grant",toJson d.grant),
        ("bytes32Outputs",toJson d.bytes32Outputs),
        ("methods",toJson (d.rows.map describeMethod)),
        ("abi",abiJsonWith d.contract.abi d.program.output)]
    else Json.mkObj [("error","duplicate ABI selector")])

end FormalEVM.DSL.Ledger
