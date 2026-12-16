import FormalEVM.DSL.Service.Source

namespace FormalEVM.DSL.Service
open Source

private def paramText (p : Param) : String :=
  let ty := match p.kind with
    | .nat => "Nat"
    | .address => "address"
    | .bool => "bool"
    | .entity n => n
    | .byte => "uint8"
    | .text => "string"
    | .bytes32 => "bytes32"
  p.name ++ (if p.storage then ": storage " else ": ") ++ ty

-- A quoted string occupies two tokens. Keep the pair atomic when looking
-- for the first declaration, even if the string itself is a keyword.
private def render : Tokens → List String
  | "\"" :: value :: ts => ("\"" ++ value ++ "\"") :: render ts
  | x :: ts => x :: render ts
  | [] => []

private def declaration (t : Transition) : String :=
  "transition " ++ t.name ++ "(" ++ String.intercalate ", " (t.params.map paramText) ++
    ") { " ++ String.intercalate " " (render t.body)

/-- Propose a self-contained extension for replay against a compatible
    base. Keep lexical scope by inserting new definitions in declaration
    order before the first method or transition. Neither the set of names
    nor this printer is trusted. Clients must compare both parsed programs. -/
def rebase (actions : List Nat) (src dst : Imports) : Except String String := do
  let (_,_,defs) ← Source.elaborate src.source src.base
  let (_,_,old) ← Source.elaborate dst.source dst.base
  let extra := defs.reverse.filter (fun t => !old.any (·.name == t.name))
  let words := render (← Source.tokenize actions)
  let i := words.findIdx (fun s => ["transition", "external", "receive", "}"].contains s)
  return String.intercalate " " (words.take i ++ extra.map declaration ++ words.drop i)

end FormalEVM.DSL.Service
