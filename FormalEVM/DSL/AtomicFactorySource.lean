import FormalEVM.DSL.AtomicFactory
import FormalEVM.DSL.Source.Blocks

/-! A closed grammar for one public registry and atomic deployment of its
    imported template. Parsed names select the ABI of AtomicFactory.Config.
    The guards and publication order correspond to its plan and commit. -/
namespace FormalEVM.DSL.AtomicFactorySource

open Source

private def types : Catalog := {entities := [("Exchange",[])]}

private def methodName (name : String) : Except String Unit := do
  fresh types [] name
  unless name.length ≤ 255 do throw "factory method name exceeds 255 bytes"

private def declaration (name : String) (ts : Tokens) : Except String (Bindings × Tokens) := do
  methodName name
  let ([p],rest) ← arguments (parameter types) ts | throw "expected a single address parameter"
  unless p.kind == .address do throw "expected address parameter"
  return (← parameters types [] [p] false, rest)

/-- Resolve each key through the creator's own parameter scope. -/
private def key (env : Bindings) (ts : Tokens) : Except String Tokens := do
  let ([v],rest) ← arguments (value types env) ts | throw "expected one key"
  unless v.expr == .arg 0 do throw "expected the creation argument as key"
  return rest

private def access (registry : String) (env : Bindings) (ts : Tokens) : Except String Tokens := do
  let name :: ts := ts | throw "missing registry access"
  unless name == registry do throw ("expected access to " ++ registry)
  key env ts

def parse (raw : List Nat) : Except String AtomicFactory.Config := do
  unless raw.length ≤ 16384 do throw "contract exceeds 16384 bytes"
  let "import" :: "Exchange" :: "contract" :: name :: "{" :: ts ← tokenize raw
    | throw "expected import Exchange and a factory contract"
  fresh types [] name
  let "public" :: "state" :: lookup :: ts := ts | throw "expected a public registry"
  let (_,":" :: "Exchange" :: "external" :: create :: ts) ← declaration lookup ts
    | throw "expected an Exchange registry followed by an external method"
  let (env,"{" :: "require" :: ts) ← declaration create ts
    | throw "expected creation guards"
  unless lookup != create && (env.lookup lookup).isNone do throw "duplicate or shadowed registry"
  let (.ne (.arg 0) (.addr 0),"&&" :: ts) ← condition types env ts
    | throw "expected a nonzero key guard"
  let "==" :: "zero" :: "let" :: binding :: "=" :: ts ← access lookup env ts
    | throw "expected an empty registry entry and a new binding"
  fresh types env binding
  unless binding != lookup do throw "deployment shadows registry"
  let "atomic" :: "deploy" :: "Exchange" :: "." :: setup :: ts := ts
    | throw "expected atomic deployment with Exchange initialization"
  methodName setup
  let ts ← key env ts
  let ["=",stored,"return",result,"}","}"] ← access lookup env ts
    | throw "expected registry assignment and return"
  unless stored == binding && result == binding do throw "must register and return the new exchange"
  return ⟨lookup,create,setup⟩

/-- Check the imported contract and setup signature. Runtime and initcode
    correspondence are checked separately by the bytecode verifier. -/
def parseLinked (raw : List Nat) (template : Contract) : Except String AtomicFactory.Config := do
  let cfg ← parse raw
  unless template.name == "Exchange" && template.valid do throw "invalid Exchange import"
  unless template.abi.select? cfg.setup .unit == some cfg.setupABI do
    throw ("expected nonpayable Exchange." ++ cfg.setup ++ "(address) without return value")
  return cfg

end FormalEVM.DSL.AtomicFactorySource
