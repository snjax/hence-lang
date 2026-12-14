import FormalEVM.DSL.BinarySource

/- Expressions for pool declarations. Arithmetic is over Nat.
   The environment distinguishes asset endpoints, LP owners, read-only
   values and writable reserve locations even where ABI types coincide. -/
namespace FormalEVM.DSL.PoolSource

abbrev Tokens := List String

private def push (word : List Char) (ts : Tokens) : Tokens :=
  if word.isEmpty then ts else String.ofList word.reverse :: ts

private def scan : List Nat → List Char → Tokens → Except String Tokens
  | [], word, ts => .ok (push word ts).reverse
  | 61 :: 61 :: bs, word, ts => scan bs [] ("==" :: push word ts)
  | 33 :: 61 :: bs, word, ts => scan bs [] ("!=" :: push word ts)
  | 62 :: 61 :: bs, word, ts => scan bs [] (">=" :: push word ts)
  | 60 :: 61 :: bs, word, ts => scan bs [] ("<=" :: push word ts)
  | 43 :: 61 :: bs, word, ts => scan bs [] ("+=" :: push word ts)
  | 45 :: 61 :: bs, word, ts => scan bs [] ("-=" :: push word ts)
  | 38 :: 38 :: bs, word, ts => scan bs [] ("&&" :: push word ts)
  | b :: bs, word, ts => do
    if b == 32 || b == 9 || b == 10 || b == 13 then return ← scan bs [] (push word ts)
    unless b < 128 do throw "expected ASCII pool source"
    let c := Char.ofNat b
    if c.isAlphanum || c == '_' then return ← scan bs (c :: word) ts
    let rest := push word ts
    unless ['[',']','{','}','(',')',':',',','=','?','+','-','*','/','.','^','>','<'].contains c do
      throw "unexpected character in pool contract"
    scan bs [] (String.singleton c :: rest)

def tokenize (raw : List Nat) : Except String Tokens := scan raw [] []

/-- The deploy block has only scalar settings. The existing PoolPlan parser
    independently validates its syntax, creator, addresses and gas bounds. -/
def deployment (raw : List Nat) : List Nat := raw.takeWhile (· != 125) ++ [125]

def tokens (raw : List Nat) : Except String Tokens := do
  unless raw.length ≤ 6144 do throw "pool project exceeds 6144 bytes"
  let prefixBytes := deployment raw
  unless prefixBytes.length ≤ 1024 do throw "deploy block exceeds 1024 bytes"
  tokenize (raw.drop prefixBytes.length)

inductive Kind where
  | nat | account | asset | coin | address | bool
  deriving BEq, Repr

def Kind.wire : Kind → Ty
  | .nat => .uint
  | .bool => .bool
  | _ => .address

structure Value where
  kind : Kind
  expr : Expr
  writable : Bool := false
  deriving Repr

abbrev Bindings := List (String × Value)

def fresh (env : Bindings) (name : String) : Except String Unit := do
  unless BinarySource.identifier name && (env.lookup name).isNone &&
      !["zero","true","false","let","msg","Provider","Asset","storage","address","call",
        "emit","view","return","state","require","transition","invariant","event","Coin",
        "const","boundary","links","endpoint","distinct"].contains name do
    throw ("invalid or shadowed name " ++ name)

def resolve (env : Bindings) (name : String) : Except String Value :=
  match env.lookup name with
  | some v => .ok v
  | none => .error ("unbound name " ++ name)

def Value.nat (x : Value) : Except String Expr :=
  if x.kind == .nat then .ok x.expr else .error "expected Nat"

def literal (token : String) : Except String Nat := do
  let digits := token.toList
  unless !digits.isEmpty && digits.length ≤ 78 && digits.all Char.isDigit do
    throw "expected a decimal number"
  return digits.foldl (fun n c => 10*n + (c.toNat - 48)) 0

/-- An entity field has its own target. Only scalar storage names and explicit
    field access can be used for assignment. A let always loses writability. -/
def atom (env : Bindings) : Tokens → Except String (Value × Tokens)
  | "msg" :: "." :: "sender" :: ts => .ok (⟨.address,.sender,false⟩,ts)
  | "Provider" :: "(" :: "msg" :: "." :: "sender" :: ")" :: ts => do
    unless (env.lookup "assetA").isSome do throw "no Provider in this pool"
    return (⟨.account,.sender,false⟩,ts)
  | "zero" :: ts => .ok (⟨.address,.addr 0,false⟩,ts)
  | "true" :: ts => .ok (⟨.bool,.boolean true,false⟩,ts)
  | "false" :: ts => .ok (⟨.bool,.boolean false,false⟩,ts)
  | x :: "." :: field :: ts => do
    let v ← resolve env x
    unless (v.kind == .account && field == "units") ||
        (v.kind == .coin && (field == "reserve" || field == "accrued")) do
      throw ("unknown entity field " ++ x ++ "." ++ field)
    return (⟨.nat,.field field v.expr,true⟩,ts)
  | x :: ts => do
    if x.toList.head?.any Char.isDigit then return (⟨.nat,.lit (← literal x),false⟩,ts)
    return (← resolve env x, ts)
  | [] => .error "expected a value"

private def operator : String → Option (Nat × (Expr → Expr → Expr))
  | "+" => some (1, Expr.add)
  | "-" => some (1, Expr.sub)
  | "*" => some (2, Expr.mul)
  | "/" => some (2, Expr.div)
  | _ => none

mutual
private def expression (env : Bindings) (prec : Nat) :
    Nat → Tokens → Except String (Value × Tokens)
  | 0, _ => .error "expression exceeds nesting limit"
  | fuel+1, ts => do
    let (v, rest) ← match ts with
      | "(" :: more => do
        let (v, ")" :: after) ← expression env 1 fuel more | throw "expected )"
        pure (v,after)
      | base :: "^" :: exp :: more => do
        let b ← literal base
        let e ← literal exp
        unless b < 2^80 && e ≤ 256 do throw "literal power out of range"
        pure (⟨.nat,.lit (b^e),false⟩,more)
      | _ => atom env ts
    operators env prec fuel v rest

private def operators (env : Bindings) (prec : Nat) :
    Nat → Value → Tokens → Except String (Value × Tokens)
  | 0, _, _ => .error "expression exceeds operator limit"
  | _+1, v, [] => .ok (v,[])
  | fuel+1, v, t :: ts => do
    let some (p,op) := operator t | return (v,t :: ts)
    if p < prec then return (v,t :: ts)
    let (rhs, rest) ← expression env (p+1) fuel ts
    operators env prec fuel ⟨.nat,op (← v.nat) (← rhs.nat),false⟩ rest
end

def value (env : Bindings) (ts : Tokens) := expression env 1 64 ts

def condition (env : Bindings) (ts : Tokens) : Except String (Expr × Tokens) := do
  let (lhs, op :: ts) ← value env ts | throw "missing comparison operator"
  let (rhs, rest) ← value env ts
  unless lhs.kind.wire == rhs.kind.wire do throw "incompatible comparison"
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
def localValue (arity : Nat) (env : Bindings) : Tokens → Except String (Value × Tokens)
  | "boundary" :: x :: "<=" :: ts => do
    fresh env x
    let (limit,"{" :: more) ← value env ts | throw "expected boundary predicate"
    let inner := (x,Value.mk .nat (.arg arity) false) :: env
    let (test,"}" :: rest) ← condition inner more | throw "unterminated boundary"
    return (⟨.nat,.boundary arity (← limit.nat) test,false⟩,rest)
  | ts => value env ts

end FormalEVM.DSL.PoolSource
