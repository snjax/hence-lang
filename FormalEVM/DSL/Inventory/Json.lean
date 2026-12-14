import FormalEVM.DSL.Inventory.Source
import FormalEVM.DSL.Json
import FormalEVM.EVM.Keccak

/- Off-chain discovery only. The kernel rechecks the original source against
   the delivered Scheme. A backend cannot use this JSON as a proof. -/
namespace FormalEVM.DSL.Inventory
open Lean

def Entry.selector (e : Entry) := EVM.methodID e.method.toSignature.canonical

private def describeMethod (e : Entry) : Json :=
  Json.mkObj ([("name",toJson e.name), ("selector",toJson e.selector),
               ("signature",toJson e.method.toSignature.canonical)] ++
    match e.op with
    | .read x => [("op","read"), ("src",toJson x)]
    | .move x y => [("op","move"), ("src",toJson x), ("dst",toJson y)])

def describe (raw : List Nat) : String :=
  Json.compress (match parse raw with
  | .error message => Json.mkObj [("error",toJson message)]
  | .ok d =>
    if (d.methods.map Entry.selector).Nodup then
      Json.mkObj [("name",toJson d.name), ("slots",toJson d.slots),
        ("initial",toJson d.initial), ("balances",toJson (d.slots.map (get (init d)))),
        ("total",toJson d.total), ("methods",toJson (d.methods.map describeMethod)),
        ("abi",abiJson d.contract.abi)]
    else Json.mkObj [("error","duplicate ABI selector")])

end FormalEVM.DSL.Inventory
