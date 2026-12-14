import FormalEVM.DSL.Source.Declarations

/- Standalone, closed contract grammar. A parser success asserts neither
   that the backend accepts the contract nor that bytecode implements it. -/
namespace FormalEVM.DSL.Source

/-- Fixed bytes32 literals use a Nat word internally. Keep their ABI names
    in the translation claim so that a uint256 of equal value cannot replace
    a bytes32 output. The current grammar permits them only as results. -/
structure Program where
  contract : Contract
  bytes32Outputs : List String := []
  deriving Repr, DecidableEq

def Program.output (p : Program) (f : Signature) : String :=
  if p.bytes32Outputs.contains f.name then "bytes32" else f.output.abi

def parse (raw : List Nat) (imports : Imports := {}) : Except String Program := do
  unless raw.length ≤ 16384 do throw "contract exceeds 16384 bytes"
  unless decide (imports.links.map Prod.fst).Nodup &&
      decide (imports.interfaces.map Prod.fst).Nodup do throw "duplicate imports"
  let "contract" :: name :: ts ← tokenize raw | throw "expected contract name"
  fresh {} [] name
  let (api,"{" :: ts) ← (match ts with
    | "implements" :: api :: more => do pure (some (← imports.lookup api),more)
    | _ => pure (none,ts)) | throw "expected a contract body"
  let (transient,ts) := match ts with
    | "guard" :: "transient" :: more => (true,more)
    | _ => (false,ts)
  let spec : Contract :=
    {name,methods := [],transient,
     events := (api.map Interface.events).getD [],errors := (api.map Interface.errors).getD []}
  let (d,ts) ← declarations imports 256 {spec} ts
  unless imports.links.isEmpty || d.linked do throw "unexpected link addresses"
  let methods ← methods d.types transient d.env 256 [] ts
  let c := {d.spec with methods := methods.map Prod.fst}
  let words := (methods.filter Prod.snd).map (·.1.name)
  match api with
  | some target =>
    unless words.isEmpty && c.implementsABI target do throw "contract does not implement the ABI"
  | none => unless c.valid do throw "invalid contract, invariants or ABI"
  return ⟨c,words⟩

structure Translation (raw : List Nat) (p : Program) (imports : Imports := {}) : Prop where
  decoded : (parse raw imports).toOption = some p

theorem Translation.unique {raw : List Nat} {a b : Program} {i : Imports}
    (ha : Translation raw a i) (hb : Translation raw b i) : a = b :=
  Option.some.inj (ha.decoded.symm.trans hb.decoded)

end FormalEVM.DSL.Source
