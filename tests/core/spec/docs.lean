import Lean.Data.Json
import Hence.Core.Spec.Parse

/- Usage: lake env lean --run tests/core/spec/docs.lean FILE
   Every line of the file is a JSON list of texts. The answer is one line for each: a list with null where the parser
   accepts the text as a whole file, and otherwise its message. Names and types are not looked at. -/

open Lean Hence.Core.Spec

def main (args : List String) : IO Unit := do
  for line in ← IO.FS.lines args.head! do
    let texts := ((Json.parse line >>= (·.getArr?)).toOption.getD #[]).map (·.getStr?.toOption.getD "")
    IO.println (Json.arr (texts.map fun t => match Surface.read t with
      | .ok _ => .null
      | .error e => .str e)).compress
