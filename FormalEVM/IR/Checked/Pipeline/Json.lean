import FormalEVM.DSL.Source.Pipeline
import FormalEVM.IR.Checked.Prepared.Json

namespace FormalEVM.DSL.Source.Pipeline
open Prepared (ast)

private def stage (s : Checked.Stage) : Lean.Json :=
  Lean.Json.mkObj [("arity", Lean.toJson s.solve.names.length),
    ("ast",ast s.solve.result), ("seed",ast s.solve.seed),
    ("fixed",Lean.toJson (s.solve.fixed.map ast)),
    ("limit",Lean.toJson s.solve.limit), ("epsilon",Lean.toJson s.solve.epsilon),
    ("keep",Lean.toJson (s.keep.map ast))]

def describe (s : Checked.Pipeline) : Lean.Json :=
  Lean.Json.mkObj [("kind","pipeline"), ("selector",Lean.toJson s.selector),
    ("arity", Lean.toJson s.names.length), ("ast",ast s.result),
    ("stages",Lean.toJson (s.stages.map stage))]

end FormalEVM.DSL.Source.Pipeline
