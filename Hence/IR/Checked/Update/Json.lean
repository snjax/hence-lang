import Hence.IR.Checked.Update.Body
import Hence.IR.Checked.Update.Front
import Hence.DSL.Fixed.Json
import Hence.IR.Checked.Pipeline.Json

namespace Hence.DSL.Source.CheckedUpdate
open Prepared (ast)

def guardJson : IR.Checked.Update.Filter.Guard → Lean.Json
  | .different i j => Lean.toJson [0,i,j]
  | .bits i n => Lean.toJson [1,i,n]

def describe (s : Checked.Update) : Lean.Json :=
  Lean.Json.mkObj [("kind","checked-update"),
    ("early",Lean.toJson ((IR.Checked.Update.Filter.active s).map guardJson)), ("selector",Lean.toJson s.selector),
    ("arity",Lean.toJson s.names.length), ("signed",Lean.toJson s.signed), ("ast",ast s.result),
    ("stages",Lean.toJson (s.stages.map Pipeline.stage)), ("fields",Lean.toJson s.fields),
    ("timed",Lean.toJson s.timed), ("viewOnly",Lean.toJson s.viewOnly),
    ("writeIndices",Lean.toJson s.indices), ("outputs",Lean.toJson (s.outputs.map ast))]

end Hence.DSL.Source.CheckedUpdate
