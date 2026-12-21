import Hence.DSL.BinarySource
import Hence.DSL.Check
import Hence.DSL.Source.Formula

/- A closed grammar over source bytes. All names, field owners, writable
   locations and relation domains come from declarations in this file. -/
namespace Hence.DSL.Source

abbrev Tokens := List String

private def push (word : List Char) (ts : Tokens) : Tokens :=
  if word.isEmpty then ts else BinarySource.keyword (String.ofList word.reverse) :: ts

private def scan : List Nat → Bool → List Char → Tokens → Except String Tokens
  | [], true, _, _ => .error "unterminated string"
  | [], false, word, ts => .ok (push word ts).reverse
  | 34 :: bs, false, word, ts => scan bs true [] (push word ts)
  | 34 :: bs, true, word, ts => scan bs false [] (String.ofList word.reverse :: "\"" :: ts)
  | b :: bs, true, word, ts => do
    unless 32 ≤ b && b < 127 do throw "expected printable ASCII"
    scan bs true (Char.ofNat b :: word) ts
  | 61 :: 61 :: bs, false, word, ts => scan bs false [] ("==" :: push word ts)
  | 33 :: 61 :: bs, false, word, ts => scan bs false [] ("!=" :: push word ts)
  | 62 :: 61 :: bs, false, word, ts => scan bs false [] (">=" :: push word ts)
  | 60 :: 61 :: bs, false, word, ts => scan bs false [] ("<=" :: push word ts)
  | 43 :: 61 :: bs, false, word, ts => scan bs false [] ("+=" :: push word ts)
  | 45 :: 61 :: bs, false, word, ts => scan bs false [] ("-=" :: push word ts)
  | 38 :: 38 :: bs, false, word, ts => scan bs false [] ("&&" :: push word ts)
  | b :: bs, false, word, ts => do
    if b == 32 || b == 9 || b == 10 || b == 13 then return ← scan bs false [] (push word ts)
    unless b < 128 do throw "expected ASCII source"
    let c := Char.ofNat b
    if c.isAlphanum || c == '_' then return ← scan bs false (c :: word) ts
    let rest := push word ts
    unless ['[',']','{','}','(',')',':',',','=','?','+','-','*','/','.','^','>','<','@'].contains c do
      throw "unexpected character in contract"
    scan bs false [] (String.singleton c :: rest)

def tokenize (raw : List Nat) : Except String Tokens := scan raw false [] []

inductive Kind where
  | nat | entity (name : String) | address | bool | byte | text | bytes32
  deriving BEq, Repr

def Kind.wire : Kind → Ty
  | .nat | .bytes32 => .uint
  | .bool => .bool
  | .byte => .uint8
  | .text => .string
  | .address | .entity _ => .address

/-- A checked family of implicit liquidity functions. The equation is
    increasing in the level. Comparisons never round an intermediate root. -/
structure Curve where
  arity : Nat
  slope : Nat
  rate : Nat
  multiplier : Nat
  degree : Nat

structure Catalog where
  entities : List (String × List String) := []
  /-- A finite product indexed by distinct address constants. -/
  columns : List ((String × String) × List Nat) := []
  relations : List (String × String × String) := []
  formulas : List (String × Formula) := []
  curves : List (String × Curve) := []
  /-- Higher powers are confined to the checked polynomial grammar. -/
  curveEquation : Bool := false
  endpoints : List (String × Interface × Dependency) := []
  /-- Only method tables with a checked minimum constraint accept this objective. -/
  ratioMinimum : Bool := false

structure Value where
  kind : Kind
  expr : Expr
  writable : Bool := false
  deriving Repr

abbrev Bindings := List (String × Value)

def fresh (types : Catalog) (env : Bindings) (name : String) : Except String Unit := do
  unless BinarySource.identifier name && (env.lookup name).isNone &&
      (types.entities.lookup name).isNone && (types.relations.lookup name).isNone &&
      (types.formulas.lookup name).isNone && (types.curves.lookup name).isNone &&
      !["zero","true","false","let","msg","storage","address","call","emit","view","return",
        "state","require","transition","invariant","event","const","boundary","links","endpoint",
        "distinct","entity","relation","uint8","bytes32","if","else","constructor","error",
        "bool","implements","extends","except","formula","self","block","then"].contains name do
    throw ("invalid or shadowed name " ++ name)

def resolve (env : Bindings) (name : String) : Except String Value :=
  match env.lookup name with
  | some v => .ok v
  | none => .error ("unbound name " ++ name)

def Value.nat (x : Value) : Except String Expr :=
  if x.kind == .nat then .ok x.expr else .error "expected UInt"

/-- Resource limit on constant folding, independent of ABI types. -/
def constantBits : Nat := 20480

def literal (token : String) : Except String Nat := do
  let digits := token.toList
  unless !digits.isEmpty && digits.all Char.isDigit do
    throw "expected a decimal number"
  let value := digits.foldl (fun n c => 10*n + (c.toNat - 48)) 0
  unless value >>> constantBits == 0 do throw "decimal constant too large"
  return value

/-- A fixed-width Solidity byte string is left aligned. The lexer admits
    printable ASCII only, so every character contributes exactly one byte. -/
def fixedBytes (s : String) : Except String Nat := do
  unless s.length ≤ 32 do throw "bytes32 literal exceeds 32 bytes"
  return s.toList.foldl (fun n c => n * 256 + c.toNat) 0 * 256^(32 - s.length)

private def construct (types : Catalog) (name : String) (e : Expr) : Except String Value := do
  let some fields := types.entities.lookup name | throw ("unknown entity " ++ name)
  unless !fields.isEmpty do throw "a linked endpoint cannot be cast from an address"
  return ⟨.entity name,e,false⟩

/-- The literal address identifies the column across upgrades. Neither
    source identifiers nor the spelling of a constant can alias this key. -/
def columnName (entity field : String) (key : Nat) : String :=
  s!"{entity}${field}${key}"

structure Column where
  entity : String
  field : String
  owner : Expr
  keys : List Nat
  index : Expr

def Column.atKey (c : Column) (key : Nat) : Expr :=
  .field (columnName c.entity c.field key) c.owner

def column (types : Catalog) (env : Bindings) (x field : String) (ts : Tokens) :
    Except String (Column × Tokens) := do
  let owner ← resolve env x
  let .entity entity := owner.kind | throw ("expected an entity " ++ x)
  let some keys := types.columns.lookup (entity,field) | throw ("unknown indexed field " ++ field)
  let (index,rest) ← match ts with
    | "msg" :: "." :: "sender" :: "]" :: rest => pure (Expr.sender, rest)
    | y :: "]" :: rest => do
      let value ← resolve env y
      unless value.kind == .address do throw "expected address for column"
      pure (value.expr,rest)
    | _ => throw "expected address followed by ]"
  if let .addr key := index then
    unless keys.contains key do throw ("address outside domain of " ++ field)
  return (⟨entity,field,owner.expr,keys,index⟩,rest)

/-- Only direct storage names, entity fields and relations are locations.
    A let captures a value and cannot become a writable alias. -/
def atom (types : Catalog) (env : Bindings) : Tokens → Except String (Value × Tokens)
  | "self" :: "." :: "balance" :: ts => do return (← resolve env "$balance",ts)
  | "self" :: ts => do return (← resolve env "$self",ts)
  | "block" :: "." :: "timestamp" :: ts => do return (← resolve env "$timestamp",ts)
  | "msg" :: "." :: "value" :: ts => do return (← resolve env "$value",ts)
  | "bytes32" :: "(" :: "\"" :: s :: ")" :: ts => do
    return (⟨.bytes32,.lit (← fixedBytes s),false⟩,ts)
  | "msg" :: "." :: "sender" :: ts => .ok (⟨.address,.sender,false⟩,ts)
  | "zero" :: ts => .ok (⟨.address,.addr 0,false⟩,ts)
  | "true" :: ts => .ok (⟨.bool,.boolean true,false⟩,ts)
  | "false" :: ts => .ok (⟨.bool,.boolean false,false⟩,ts)
  | "\"" :: s :: ts => .ok (⟨.text,.text s,false⟩,ts)
  | "uint8" :: "(" :: n :: ")" :: ts => do return (⟨.byte,.byte (← literal n),false⟩,ts)
  | name :: "(" :: "msg" :: "." :: "sender" :: ")" :: ts => do
    return (← construct types name .sender,ts)
  | name :: "(" :: x :: ")" :: ts => do
    let v ← resolve env x
    unless v.kind == .address do throw "expected address for entity"
    return (← construct types name v.expr,ts)
  | name :: "(" :: x :: "," :: y :: ")" :: ts => do
    let some (a,b) := types.relations.lookup name | throw ("unknown relation " ++ name)
    let left ← resolve env x
    let right ← resolve env y
    unless left.kind == .entity a && right.kind == .entity b do
      throw ("invalid arguments to relation " ++ name)
    return (⟨.nat,.relation name left.expr right.expr,true⟩,ts)
  | x :: "." :: field :: "[" :: ts => do
    let (c,rest) ← column types env x field ts
    let .addr key := c.index | throw "reading an indexed field requires a declared address constant"
    return (⟨.nat,c.atKey key,true⟩,rest)
  | x :: "." :: field :: ts => do
    let v ← resolve env x
    let .entity t := v.kind | throw ("expected an entity " ++ x)
    unless (types.entities.lookup t).any (·.contains field) do
      throw ("unknown entity field " ++ x ++ "." ++ field)
    return (⟨.nat,.field field v.expr,true⟩,ts)
  | x :: ts => do
    if x.toList.head?.any Char.isDigit then return (⟨.nat,.lit (← literal x),false⟩,ts)
    return (← resolve env x, ts)
  | [] => .error "expected a value"

private def items {α : Type} {m : Type → Type} [Monad m] [MonadExcept String m] (one : Tokens → m (α × Tokens)) :
    Nat → Tokens → m (List α × Tokens)
  | 0, _ => throw "too many arguments"
  | n+1, ts => do
    let (v, sep :: more) ← one ts | throw "unterminated list"
    if sep == ")" then return ([v], more)
    unless sep == "," do throw "expected , or )"
    let (vs, rest) ← items one n more
    return (v :: vs, rest)

def argumentsM {α : Type} {m : Type → Type} [Monad m] [MonadExcept String m] (one : Tokens → m (α × Tokens)) :
    Tokens → m (List α × Tokens)
  | "(" :: ")" :: ts => pure ([],ts)
  | "(" :: ts => items one 16 ts
  | _ => throw "expected ("

def arguments {α : Type} (one : Tokens → Except String (α × Tokens)) :=
  argumentsM one

private def operator : String → Option (Nat × (Expr → Expr → Expr))
  | "+" => some (1, Expr.add)
  | "-" => some (1, Expr.sub)
  | "*" => some (2, Expr.mul)
  | "/" => some (2, Expr.div)
  | _ => none

mutual
private def expression (types : Catalog) (env : Bindings) (prec : Nat) :
    Nat → Tokens → Parsing (Value × Tokens)
  | 0, _ => throw "expression exceeds nesting limit"
  | fuel+1, ts => do
    let (v, rest) ← match ts with
      | "(" :: more => do
        let (v, ")" :: after) ← expression types env 1 fuel more | throw "expected )"
        pure (v,after)
      | base :: "^" :: exp :: more => do
        if let some v := env.lookup base then
          unless exp == "2" || types.curveEquation do throw "only squares are supported for named values"
          let x ← v.nat
          let power ← match exp with
            | "2" => pure (Expr.mul x x)
            | "3" => pure (.mul (.mul x x) x)
            | "4" => pure (.mul (.mul (.mul x x) x) x)
            | _ => throw "expected exponent 2, 3 or 4"
          pure (⟨.nat,power,false⟩,more)
        else
          let b ← literal base
          let e ← literal exp
          -- Reject oversized powers before evaluating them. The estimate is
          -- a lower bound, so check the exact result against the same budget.
          unless e ≤ constantBits && b.log2 * e < constantBits do
            throw "literal power out of range"
          let n := b^e
          unless n >>> constantBits == 0 do throw "literal power out of range"
          pure (⟨.nat,.lit n,false⟩,more)
      | name :: "(" :: more => do
        let some f := types.formulas.lookup name | atom types env ts
        let (args,after) ← argumentsM (expression types env 1 fuel) ("(" :: more)
        let expanded ← f.expand (← args.mapM (fun v => do return ← v.nat))
        pure (⟨.nat,expanded,false⟩,after)
      | _ => atom types env ts
    Work.expression v.expr
    operators types env prec fuel v rest

private def operators (types : Catalog) (env : Bindings) (prec : Nat) :
    Nat → Value → Tokens → Parsing (Value × Tokens)
  | 0, _, _ => throw "expression exceeds operator limit"
  | _+1, v, [] => pure (v,[])
  | fuel+1, v, t :: ts => do
    let some (p,op) := operator t | return (v,t :: ts)
    if p < prec then return (v,t :: ts)
    let (rhs, rest) ← expression types env (p+1) fuel ts
    Work.step
    operators types env prec fuel ⟨.nat,op (← v.nat) (← rhs.nat),false⟩ rest
end

def valueP (types : Catalog) (env : Bindings) (ts : Tokens) := expression types env 1 64 ts

def conditionP (types : Catalog) (env : Bindings) (ts : Tokens) : Parsing (Expr × Tokens) := do
  let (lhs, op :: ts) ← valueP types env ts | throw "missing comparison operator"
  let (rhs, rest) ← valueP types env ts
  unless lhs.kind.wire == rhs.kind.wire &&
      (lhs.kind == .bytes32) == (rhs.kind == .bytes32) do throw "incompatible comparison"
  if op == "==" then return (.eq lhs.expr rhs.expr,rest)
  if op == "!=" then return (.ne lhs.expr rhs.expr,rest)
  let x ← lhs.nat
  let y ← rhs.nat
  match op with
  | ">=" => return (.le y x,rest)
  | "<=" => return (.le x y,rest)
  | ">" => return (.lt y x,rest)
  | "<" => return (.lt x y,rest)
  | _ => throw "expected comparison"

/-- A boundary binds its test variable after the external arguments.
    Inner transitions use the arity of the enclosing method. Neither the
    witness nor the local name is exposed to the EVM caller. -/
def localValueP (arity : Nat) (types : Catalog) (env : Bindings) : Tokens → Parsing (Value × Tokens)
  | "boundary" :: x :: "<=" :: ts => do
    fresh types env x
    let (limit,"{" :: more) ← valueP types env ts | throw "expected boundary predicate"
    let inner := (x,Value.mk .nat (.arg arity) false) :: env
    let (test,"}" :: rest) ← conditionP types inner more | throw "unterminated boundary"
    return (⟨.nat,.boundary arity (← limit.nat) test,false⟩,rest)
  | ts => valueP types env ts

def value (types : Catalog) (env : Bindings) (ts : Tokens) := runParser (valueP types env ts)
def condition (types : Catalog) (env : Bindings) (ts : Tokens) := runParser (conditionP types env ts)
def localValue (arity : Nat) (types : Catalog) (env : Bindings) (ts : Tokens) :=
  runParser (localValueP arity types env ts)

end Hence.DSL.Source
