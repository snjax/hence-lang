import FormalEVM.DSL.Core

/- Closed input language for external pure two-argument functions. The lexer,
   precedence rules, binder lookup and resulting AST are plain definitions.
   No Lean parser, elaborator, tactics or user syntax participate in parsing. -/
namespace FormalEVM.DSL.BinarySource

private def push (word : List Char) (ts : List String) : List String :=
  if word.isEmpty then ts else String.ofList word.reverse :: ts

private def lex : List Nat → List Char → List String → Except String (List String)
  | [], word, ts => .ok (push word ts).reverse
  | 33 :: 61 :: bs, word, ts => lex bs [] ("!=" :: push word ts)
  | 60 :: 61 :: bs, word, ts => lex bs [] ("<=" :: push word ts)
  | b :: bs, word, ts => do
    if b == 9 || b == 10 || b == 13 || b == 32 then
      return ← lex bs [] (push word ts)
    unless b < 128 do throw "expected ASCII"
    let c := Char.ofNat b
    if c.isAlphanum || c == '_' then return ← lex bs (c :: word) ts
    unless ['{','}','(',')',':',',','=','+','-','*','/','.','^'].contains c do
      throw "unexpected character in contract"
    lex bs [] (String.singleton c :: push word ts)

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => (c.isAlpha || c == '_') && rest.all (fun t => t.isAlphanum || t == '_') &&
    !["contract", "external", "pure", "Nat"].contains s

private def atom (x y s : String) : Except String Expr := do
  if s == x then return .arg 0
  if s == y then return .arg 1
  let digits := s.toList
  unless !digits.isEmpty && digits.all Char.isDigit do
    throw "expected a parameter, a decimal natural or a parenthesized expression"
  return .lit (digits.foldl (fun n c => 10*n + (c.toNat - 48)) 0)

private def operator : String → Option (Nat × (Expr → Expr → Expr))
  | "+" => some (1, Expr.add)
  | "-" => some (1, Expr.sub)
  | "*" => some (2, Expr.mul)
  | "/" => some (2, Expr.div)
  | _ => none

/- Raising the minimum precedence on the right makes each operator
   left associative. Parentheses reset it to the lowest precedence. -/
mutual
private def expression (x y : String) (prec : Nat) :
    Nat → List String → Except String (Expr × List String)
  | 0, _ => .error "expression exceeds token budget"
  | _+1, [] => .error "missing expression"
  | fuel+1, t :: ts => do
    let (lhs, rest) ← if t == "(" then do
        let (e, ")" :: rest) ← expression x y 1 fuel ts | throw "expected )"
        pure (e, rest)
      else pure (← atom x y t, ts)
    operators x y prec fuel lhs rest

private def operators (x y : String) (prec : Nat) :
    Nat → Expr → List String → Except String (Expr × List String)
  | 0, _, _ => .error "expression exceeds token budget"
  | _+1, lhs, [] => .ok (lhs, [])
  | fuel+1, lhs, t :: ts => do
    let some (p, op) := operator t | return (lhs, t :: ts)
    if p < prec then return (lhs, t :: ts)
    let (rhs, rest) ← expression x y (p+1) fuel ts
    operators x y prec fuel (op lhs rhs) rest
end

/-- Parse one expression, leaving any subsequent statements for the enclosing grammar. -/
def formula (x y : String) (ts : List String) : Except String (Expr × List String) :=
  expression x y 1 (2 * ts.length + 2) ts

private def methods : Nat → List String → List Method → Except String (List Method)
  | 0, _, _ => .error "method list exceeds token budget"
  | _+1, ["}"], acc =>
    if acc.isEmpty then .error "expected at least one method" else .ok acc.reverse
  | fuel+1, "external" :: "pure" :: name :: "(" :: x :: ":" :: "Nat" :: "," ::
      y :: ":" :: "Nat" :: ")" :: "=" :: ts, acc => do
    unless identifier name && identifier x && identifier y do throw "invalid name"
    if x == y then throw "duplicate parameter"
    if acc.any (fun m => m.name == name) then throw "duplicate method"
    let (result, rest) ← expression x y 1 fuel ts
    let m : Method := ⟨⟨name, [.uint, .uint], .uint, .pure⟩, [], result⟩
    methods fuel rest (m :: acc)
  | _, _, _ => .error "expected external pure method(x: Nat, y: Nat) = expression or final }"

def header (raw : List Nat) : Except String (String × List String) := do
  unless raw.length ≤ 4096 do throw "contract exceeds 4096 bytes"
  let "contract" :: name :: "{" :: ts ← lex raw [] [] | throw "expected contract Name { ... }"
  unless identifier name && name.toList.head?.any Char.isAlpha do throw "invalid contract name"
  return (name, ts)

def parse (raw : List Nat) : Except String Contract := do
  let (name, ts) ← header raw
  let ms ← methods (2 * ts.length + 2) ts []
  return {name, methods := ms}

/-- The success witness is indexed by the exact input bytes, including spaces.
    Distinct spellings cannot share the same witness by definitional equality. -/
structure Translation (raw : List Nat) (model : Contract) : Prop where
  decoded : (parse raw).toOption = some model

/-- Check the byte index first, before elaborating potentially expensive model
    conversions. Shared by the pure and stateful profile certificates. -/
theorem exactSource {raw : List Nat} {model : Contract} {P : List Nat → Contract → Prop}
    {goal : Prop} (target : List Nat) (parsed : P raw model)
    (same : raw = target) (finish : P target model → goal) : goal :=
  finish (same ▸ parsed)

end FormalEVM.DSL.BinarySource
