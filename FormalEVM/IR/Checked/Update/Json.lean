import FormalEVM.IR.Checked.Update.Body
import FormalEVM.DSL.Fixed.Json
import FormalEVM.IR.Checked.Pipeline.Json

namespace FormalEVM.DSL.Source.CheckedUpdate
open Prepared (ast)

def describe (s : Checked.Update) : Lean.Json :=
  Lean.Json.mkObj [("kind","checked-update"), ("selector",Lean.toJson s.selector),
    ("arity",Lean.toJson s.names.length), ("signed",Lean.toJson s.signed), ("ast",ast s.result),
    ("stages",Lean.toJson (s.stages.map Pipeline.stage)), ("fields",Lean.toJson s.fields),
    ("timed",Lean.toJson s.timed), ("viewOnly",Lean.toJson s.viewOnly),
    ("writeIndices",Lean.toJson s.indices), ("outputs",Lean.toJson (s.outputs.map ast))]

end FormalEVM.DSL.Source.CheckedUpdate
