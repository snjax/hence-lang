import FormalEVM.DSL.Fixed.Syntax

/-! Complete an indexed transfer or a supply change from the contract's
    conservation law. The result uses the ordinary simultaneous update and
    goes through the same invariant, bytecode and storage checks. -/
namespace FormalEVM.DSL.Fixed.Concise
open Lean
open scoped FormalEVM.DSL.Fixed

scoped syntax ident "[" term "]" "=" "?" : wireWrite
scoped syntax ident "=" "?" : wireWrite

private abbrev Write := TSyntax `wireWrite

private def unknown : Write → Option (Ident × Option Term)
  | `(wireWrite| $k:ident [$i] = ?) => some (k, some i)
  | `(wireWrite| $k:ident = ?) => some (k, none)
  | _ => none

-- A similarly named helper, a disjunction or an invariant about a different
-- state is not evidence for conservation.
private def totals (s : Ident) (ps : Array Term) : MacroM (Array (Name × Name)) := do
  let mut pairs := #[]
  for p in ps do
    if let `($fn:ident $book:ident $total:ident) := p then
      let .str b f := book.getId | continue
      let .str t g := total.getId | continue
      if b == s.getId && t == s.getId &&
          (← Macro.resolveGlobalName fn.getId) == [(`FormalEVM.DSL.Fixed.sumsTo, [])] then
        pairs := pairs.push (.str .anonymous f, .str .anonymous g)
  return pairs

private def complete (pairs : Array (Name × Name)) (ws : Array Write) (w : Write) :
    MacroM Write := do
  let some (k, cell) := unknown w | return w
  let #[(book,total)] := pairs.filter (fun (b,t) => k.getId == if cell.isSome then b else t)
    | Macro.throwErrorAt w "expected one matching invariant sumsTo on the balance and supply fields"
  let others := ws.filter fun x => x.raw[0].getId == if cell.isSome then total else book
  let changes := ws.filter fun x => x.raw[0].getId == k.getId
  let transfer := cell.isSome && changes.size == 2 && others.isEmpty
  unless transfer || (changes.size == 1 && others.size == 1) do
    Macro.throwErrorAt w "ambiguous balance change in a conserved update"
  let deltas := if transfer then changes else others
  let #[delta] := deltas.filter (fun x => (unknown x).isNone)
    | Macro.throwErrorAt w "expected exactly one explicit delta to determine this value"
  if let some i := cell then
    match delta with
    | `(wireWrite| $_:ident [$_] -= $n) => `(wireWrite| $k:ident [$i] += $n)
    | `(wireWrite| $_:ident [$_] += $n) => `(wireWrite| $k:ident [$i] -= $n)
    | `(wireWrite| $_:ident += $n) => `(wireWrite| $k:ident [$i] += $n)
    | `(wireWrite| $_:ident -= $n) => `(wireWrite| $k:ident [$i] -= $n)
    | _ => Macro.throwErrorAt w "expected a balance or supply change with += or -="
  else
    match delta with
    | `(wireWrite| $_:ident [$_] += $n) => `(wireWrite| $k:ident += $n)
    | `(wireWrite| $_:ident [$_] -= $n) => `(wireWrite| $k:ident -= $n)
    | _ => Macro.throwErrorAt w "expected a balance change with += or -="

def inferUpdates (s : Ident) (ps : Array Term) (row : TSyntax cat) : MacroM (TSyntax cat) := do
  let out ← row.raw.replaceM fun stx => do
    let `(update $base:ident { $ws:wireWrite,* } $[emit $ls:wireLog]*) := stx | return none
    let writes := ws.getElems
    unless writes.any (unknown · |>.isSome) do return none
    unless base.getId == s.getId do Macro.throwErrorAt base "expected the declared contract state"
    let updates ← writes.mapM (complete (← totals s ps) writes)
    return some (← `(update $base:ident { $updates:wireWrite,* } $[emit $ls:wireLog]*)).raw
  return ⟨out⟩

end FormalEVM.DSL.Fixed.Concise
