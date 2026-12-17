import FormalEVM.DSL.Fixed.Syntax

/-! Complete a scalar change, an indexed transfer or a supply change from the contract's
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

private structure Law where
  book : Name
  -- Every occurrence counts. Only a single changed additive term can
  -- inherit the exact delta of the book. In particular Nat.sub truncates.
  terms : Array (Name × Bool)

private partial def dependencies (s : Ident) (e : Term) (additive := true) :
    MacroM (Array (Name × Bool)) := do
  match e with
  | `(($x)) => return ← dependencies s x additive
  | `($_:num) => return #[]
  | `($x + $y) => return (← dependencies s x additive) ++ (← dependencies s y additive)
  | `($x - $y) | `($x * $y) | `($x / $y) | `($x ^ $y) =>
    return (← dependencies s x false) ++ (← dependencies s y false)
  | `($x:ident) =>
    if let .str b f := x.getId then
      if b == s.getId then return #[(.str .anonymous f, additive)]
  | _ => pure ()
  Macro.throwErrorAt e "expected a supply expression over state fields and numerals"

-- Descend only through parentheses and conjunctions. A conservation law
-- under an implication or disjunction need not hold in the current state.
private partial def clauses (p : Term) : MacroM (Array Term) := do
  match p with
  | `(($q)) => clauses q
  | `($l ∧ $r) => return (← clauses l) ++ (← clauses r)
  | _ => return #[p]

private def totals (s : Ident) (p : Term) : MacroM (Array Law) := do
  match p with
  | `($fn:ident $book:ident $total) =>
    if let .str b f := book.getId then
      if b == s.getId &&
          (← Macro.resolveGlobalName fn.getId) == [(`FormalEVM.DSL.Fixed.sumsTo, [])] then
        return #[⟨.str .anonymous f, ← dependencies s total⟩]
  | _ => pure ()
  return #[]

-- Only sums of fields and literals admit cancellation by syntax alone.
-- In particular a truncated Nat subtraction cannot determine either input.
private partial def sumFields (s : Ident) (e : Term) : MacroM (Option (Array Name)) := do
  match e with
  | `(($x)) => return ← sumFields s x
  | `($_:num) => return some #[]
  | `($x + $y) =>
    let some a ← sumFields s x | return none
    let some b ← sumFields s y | return none
    return some (a ++ b)
  | `($x:ident) =>
    if let .str b f := x.getId then
      if b == s.getId then return some #[.str .anonymous f]
  | _ => pure ()
  return none

private abbrev Equation := Array (Name × Bool)

private def equation? (s : Ident) (p : Term) : MacroM (Option Equation) := do
  let `($l = $r) := p | return none
  let some left ← sumFields s l | return none
  let some right ← sumFields s r | return none
  return some (left.map (·,true) ++ right.map (·,false))

private def scalar (eq : Equation) (ws : Array Write) (w : Write) (k : Ident) : MacroM Write := do
  let #[(_,side)] := eq.filter (·.1 == k.getId)
    | Macro.throwErrorAt w "expected one occurrence of the unknown field in the equality"
  let others := eq.filter fun t => t.1 != k.getId && ws.any (·.raw[0].getId == t.1)
  let #[(name,otherSide)] := others
    | Macro.throwErrorAt w "expected exactly one other changed field in the equality"
  let #[delta] := ws.filter (·.raw[0].getId == name)
    | Macro.throwErrorAt w "expected one change of the other field"
  -- Deltas on opposite sides have the same sign. Deltas on a single side cancel.
  match delta with
  | `(wireWrite| $_:ident += $n) =>
    if side == otherSide then `(wireWrite| $k:ident -= $n) else `(wireWrite| $k:ident += $n)
  | `(wireWrite| $_:ident -= $n) =>
    if side == otherSide then `(wireWrite| $k:ident += $n) else `(wireWrite| $k:ident -= $n)
  | _ => Macro.throwErrorAt w "expected an explicit scalar change with += or -="

private def complete (pairs : Array Law) (eqs : Array Equation) (ws : Array Write) (w : Write) :
    MacroM Write := do
  let some (k, cell) := unknown w | return w
  let matchesBook := pairs.filter fun l =>
    if cell.isSome then k.getId == l.book else l.terms.any (·.1 == k.getId)
  if cell.isNone then
    let applicable := eqs.filter fun eq => eq.any (·.1 == k.getId)
    if applicable.isEmpty && matchesBook.isEmpty then
      Macro.throwErrorAt w "expected one matching invariant sumsTo or equality between sums of fields"
    unless applicable.isEmpty do
      let #[eq] := applicable | Macro.throwErrorAt w "multiple matching conservation equalities"
      unless matchesBook.isEmpty do Macro.throwErrorAt w "ambiguous scalar and balance conservation laws"
      return ← scalar eq ws w k
  let #[law] := matchesBook
    | Macro.throwErrorAt w "expected one matching invariant sumsTo on the balance and supply fields"
  let touched := law.terms.filter fun t => ws.any (·.raw[0].getId == t.1)
  unless touched.isEmpty || (touched.size == 1 && touched.all (·.2)) do
    Macro.throwErrorAt w "expected one changed additive supply term or a fixed total"
  let others := ws.filter fun x => if cell.isSome then touched.any (·.1 == x.raw[0].getId)
                                  else x.raw[0].getId == law.book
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
    let conditions := (← ps.mapM clauses).flatten
    let laws := (← conditions.mapM (totals s)).flatten
    let eqs := (← conditions.mapM (equation? s)).filterMap id
    let updates ← writes.mapM (complete laws eqs writes)
    return some (← `(update $base:ident { $updates:wireWrite,* } $[emit $ls:wireLog]*)).raw
  return ⟨out⟩

end FormalEVM.DSL.Fixed.Concise
