import Hence.DSL.TokenSource.Model
import Hence.DSL.BinarySource

namespace Hence.DSL.TokenSource

abbrev Tokens := List String
abbrev Value := Ty × Expr
abbrev Bindings := List (String × Value)

private def push (word : List Char) (ts : Tokens) : Tokens :=
  if word.isEmpty then ts else BinarySource.keyword (String.ofList word.reverse) :: ts

/-- The executable grammar consumes the actual bytes, including whitespace.
    Quoted strings deliberately have no escape syntax. -/
private def scan : List Nat → Bool → List Char → Tokens → Except String Tokens
  | [], true, _, _ => .error "unterminated string"
  | [], false, w, ts => .ok (push w ts).reverse
  | 34 :: bs, false, w, ts => scan bs true [] (push w ts)
  | 34 :: bs, true, w, ts => scan bs false [] (String.ofList w.reverse :: "\"" :: ts)
  | b :: bs, true, w, ts => do
    unless 32 ≤ b && b < 127 do throw "expected printable ASCII"
    scan bs true (Char.ofNat b :: w) ts
  | 33 :: 61 :: bs, false, w, ts => scan bs false [] ("!=" :: push w ts)
  | 62 :: 61 :: bs, false, w, ts => scan bs false [] (">=" :: push w ts)
  | 60 :: 61 :: bs, false, w, ts => scan bs false [] ("<=" :: push w ts)
  | 43 :: 61 :: bs, false, w, ts => scan bs false [] ("+=" :: push w ts)
  | 45 :: 61 :: bs, false, w, ts => scan bs false [] ("-=" :: push w ts)
  | b :: bs, false, w, ts => do
    if b == 9 || b == 10 || b == 13 || b == 32 then return ← scan bs false [] (push w ts)
    unless b < 128 do throw "expected ASCII"
    let c := Char.ofNat b
    if c.isAlphanum || c == '_' then return ← scan bs false (c :: w) ts
    unless ['{','}','(',')',':',',','=','?','-','.','^'].contains c do
      throw "unexpected character in token contract"
    scan bs false [] (String.singleton c :: push w ts)

def header (raw : List Nat) : Except String (String × Tokens) := do
  unless raw.length ≤ 4096 do throw "contract exceeds 4096 bytes"
  let "contract" :: name :: ts ← scan raw false [] [] | throw "expected contract Name"
  unless BinarySource.identifier name && name.toList.head?.any Char.isUpper do
    throw "expected an uppercase contract name"
  return (name, ts)

def natural (s : String) : Except String Nat := do
  let digits := s.toList
  unless !digits.isEmpty && digits.length ≤ 78 && digits.all Char.isDigit do
    throw "expected decimal natural number"
  return digits.foldl (fun n c => 10*n + (c.toNat - 48)) 0

def amount : Tokens → Except String (Nat × Tokens)
  | base :: "^" :: exp :: ts => do
    let b ← natural base
    let e ← natural exp
    unless b < 2^80 && e ≤ 256 do throw "literal power out of range"
    return (b ^ e, ts)
  | n :: ts => do return (← natural n, ts)
  | [] => .error "missing amount"

def fresh (env : Bindings) (id : String) : Except String Unit := do
  unless BinarySource.identifier id && !(env.lookup id).isSome &&
      !["msg","zero","Account","uint8","true","false","if","let","return","require",
        "else","emit","view","transition","constructor","limit"].contains id do
    throw ("invalid or shadowed name " ++ id)

def expect (v : Value) (ty : Ty) : Except String Expr := do
  unless v.1 == ty do throw ("expected " ++ ty.abi)
  return v.2

def ref (env : Bindings) (id : String) : Except String Value := do
  match id with
  | "true" => return (.bool, .boolean true)
  | "false" => return (.bool, .boolean false)
  | "zero" => return (.address, .addr 0)
  | _ =>
    if let some v := env.lookup id then return v
    unless id.toList.head?.any Char.isDigit do throw ("unbound name " ++ id)
    return (.uint, .lit (← natural id))

private def address (env : Bindings) (id : String) : Except String Expr := do
  expect (← ref env id) .address

def value (env : Bindings) : Tokens → Except String (Value × Tokens)
  | "Account" :: "(" :: "msg" :: "." :: "sender" :: ")" :: ts =>
    .ok ((.address, .sender), ts)
  | "limit" :: "(" :: x :: "," :: y :: ")" :: ts => do
    return ((.uint, .relation "limit" (← address env x) (← address env y)), ts)
  | x :: "." :: "balance" :: ts => do return ((.uint, .field "balance" (← address env x)), ts)
  | "uint8" :: "(" :: n :: ")" :: ts => do return ((.uint8, .byte (← natural n)), ts)
  | "\"" :: text :: ts => .ok ((.string, .text text), ts)
  | x :: ts => do return (← ref env x, ts)
  | [] => .error "missing expression"

def condition (env : Bindings) (ts : Tokens) : Except String (Expr × Tokens) := do
  let (a, op :: ts) ← value env ts | throw "missing comparison operator"
  let (b, rest) ← value env ts
  let rhs ← expect b a.1
  if op == "!=" then return (.ne a.2 rhs, rest)
  let lhs ← expect a .uint
  if op == ">=" then return (.le rhs lhs, rest)
  if op == "<=" then return (.le lhs rhs, rest)
  throw "expected !=, >= or <="

private def params (env : Bindings) (i : Nat) : Tokens → Except String (Bindings × Tokens)
  | x :: ":" :: t :: sep :: ts => do
    fresh env x
    let ty ← match t with
      | "Account" => pure Ty.address
      | "UInt" => pure Ty.uint
      | _ => throw "expected Account or UInt"
    let arg := (x, ty, Expr.arg i)
    if sep == ")" then return ([arg], ts)
    unless sep == "," do throw "expected , or ) after parameter"
    let (args, rest) ← params (arg :: env) (i+1) ts
    return (arg :: args, rest)
  | _ => .error "expected a named parameter"

def parameters (env : Bindings) : Tokens → Except String (Bindings × Tokens)
  | "(" :: ")" :: ts => .ok ([], ts)
  | "(" :: ts => params env 0 ts
  | _ => .error "expected parameter list"

def invocation (env : Bindings) : Tokens → Except String (Notice × Tokens)
  | name :: "(" :: x :: ")" :: ts => do
    let a ← ref env x
    return (⟨name,[a.1],[a.2]⟩, ts)
  | name :: "(" :: x :: "," :: y :: "," :: z :: ")" :: ts => do
    let vs ← [x,y,z].mapM (ref env)
    return (⟨name, vs.map Prod.fst, vs.map Prod.snd⟩, ts)
  | _ => .error "expected one or three named arguments"

end Hence.DSL.TokenSource
