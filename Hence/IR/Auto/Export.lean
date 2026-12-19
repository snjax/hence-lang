import Hence.IR.Auto.Spec
import Hence.DSL.Source.Factory

/- Pure serialization shared by build-time discovery and the standalone parser.
   Verification still starts from approved source bytes, never from this JSON. -/
open Lean Hence
namespace Hence.DSL
deriving instance ToJson for Ty, Mutability, Expr, Dependency, Policy, Signature, Interaction,
  Notice, Change, Clause, Rule, Method, Invariant, Event, ErrorDef, Contract, Source.Program
end Hence.DSL

def Hence.IR.Auto.exportJson (p : DSL.Source.Program) (entry : Option DSL.Method := none) : Json :=
  let (abi, extra) := match entry with
    | none => (p.abiJson, [])
    | some ctor => ((⟨p, ctor⟩ : DSL.Source.Factory).abiJson, [("constructor", toJson ctor)])
  Json.mkObj ([("ast", toJson p), ("abi", abi),
    ("eventTags", toJson (p.contract.events.map IR.Auto.eventTag)),
    ("errorTags", toJson (p.contract.errors.map IR.Auto.errorTag)),
    ("selectors", toJson (p.contract.methods.map fun m => EVM.methodID m.toSignature.canonical))] ++ extra)
