import Hence.Core.Theory.Audit

/- Usage: lake env lean --run scripts/core_theorem.lean [--package MODULE] --results MODULE... --help MODULE...
   Checks compiled theorems once more, and prints what each of them says and rests on, as JSON. The theorems of the modules
   behind --results are listed, those behind --help are only used. With --package each theorem is also carried over to the
   contract of this certificate. scripts/core_theorem.py starts it, usually as a compiled program. -/
open Lean Hence.Core.Theory

def named (x : String) : Name := (x.splitOn ".").foldl .str .anonymous

unsafe def main (args : List String) : IO UInt32 := do
  try
    let (package,rest) := match args with | "--package" :: x :: rest => (some (named x),rest) | _ => (none,args)
    let "--results" :: rest := rest | throw (.userError "--results is missing")
    let (results,help) := rest.span (· != "--help")
    IO.println (← Audit.main ((results ++ help.drop 1).map named) (results.map named) package).compress
    return 0
  catch e => IO.eprintln e; return 1
