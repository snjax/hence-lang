import FormalEVM.DSL.Source.Json
import FormalEVM.DSL.Semantics

namespace FormalEVM.DSL.Source

/-- A deployment entry has parameters but no selector. Keeping it outside
    the runtime method table prevents dispatch to it after creation. -/
structure Factory where
  program : Program
  entry : Method
  deriving Repr, DecidableEq

namespace Factory

/-- The scalar grammar shares declaration, scope, expression, rule and
    method parsers with ordinary closed contracts. The parameterized
    constructor ends the declaration list, before the method table. -/
def elaborate (raw : List Nat) : Except String (Declarations × Factory) := runParser do
  unless raw.length ≤ 16384 do throw "contract exceeds 16384 bytes"
  let "contract" :: name :: "{" :: ts ← tokenize raw | throw "expected a contract"
  fresh {} [] name
  let (d,"constructor" :: more) ← declarationsP {} 256 {spec := {name,methods := []}, checked := some []} ts
    | throw "expected a constructor with arguments"
  if d.constructorSeen then throw "duplicate constructor"
  let (ps,"{" :: rest) ← arguments (parameter d.types) more | throw "expected constructor body"
  if ps.isEmpty then throw "expected constructor parameters"
  let env ← parameters d.types d.env ps false
  let b ← blockP d.types d.env ps.length 64 env [] 0 rest
  if b.result.isSome then throw "constructor cannot return a value"
  let body ← Storage.checked (d.checked.getD []) b.rules (creation := true)
  let entry : Method :=
    {name := "constructor", inputs := ps.map (·.kind.wire),
     output := .unit, mutability := .nonpayable, body}
  let (methods,_) ← methodTableP d.types false d.env 256 [] b.rest
  let methods ← Storage.methods (d.checked.getD []) methods
  let spec := {d.spec with methods := methods.map Prod.fst}
  let words := (methods.filter Prod.snd).map (·.1.name)
  unless spec.valid && entry.valid spec do throw "invalid contract, constructor or ABI"
  return (d, ⟨⟨spec,words⟩,entry⟩)

def parse (raw : List Nat) : Except String Factory := do
  return (← elaborate raw).2

structure Translation (raw : List Nat) (f : Factory) : Prop where
  decoded : (parse raw).toOption = some f

def initializes (f : Factory) (creator : Nat) (args : List Nat) (replies : List Reply)
    (out : Outcome) (next : State) : Prop :=
  f.program.contract.valid = true ∧ f.entry.valid f.program.contract = true ∧
  Ty.address.fits creator = true ∧ f.entry.toSignature.accepts args = true ∧
  ∃ p, f.entry.execute {args,sender := creator} replies = some p ∧ out = p.toOutcome ∧
    p.realizes f.program.contract empty next

open Lean in
def abiJson (f : Factory) : Lean.Json :=
  let inputs := f.entry.inputs.map fun t => Json.mkObj [("name",""),("type",toJson t.abi)]
  let ctor := Json.mkObj [("type","constructor"),("stateMutability","nonpayable"),("inputs",toJson inputs)]
  match f.program.abiJson with
  | .arr methods => .arr (#[ctor] ++ methods)
  | _ => .null

end Factory
end FormalEVM.DSL.Source
