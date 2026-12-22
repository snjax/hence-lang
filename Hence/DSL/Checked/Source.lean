import Hence.DSL.Checked
import Hence.DSL.BinarySource.Header

/-! Restricted grammar for a checked expression. Symbols resolve to the
    position of the corresponding Nat in the method's formal parameters.
    Existing pure source syntax continues to use BinarySource.parse. -/
namespace Hence.DSL.Checked

structure Source where
  contract : String
  method : String
  names : List String
  result : Expr
  deriving Repr

private def binder (name : String) : Bool :=
  BinarySource.identifier name && name != "checked"

private def params (wire : Bool) : Nat → List String → List String → List Nat →
    Except String (List String × List Nat × List String)
  | fuel+1, x::":"::"UInt"::tail, names, signed => do
    unless binder x && !names.contains x do throw "expected a fresh parameter name"
    let (signed,tail) := match wire,tail with
      | true,"via"::"int128"::rest => (signed ++ [names.length],rest)
      | _,_ => (signed,tail)
    let sep::rest := tail | throw "expected , or )"
    let names := names ++ [x]
    if sep == ")" then return (names,signed,rest)
    unless sep == "," do throw "expected , or )"
    params wire fuel rest names signed
  | _, _, _, _ => .error "expected a parameter of type UInt"

private def op : String → Option (Nat × Bin)
  | "+" => some (1,.add)
  | "-" => some (1,.sub)
  | "*" => some (2,.mul)
  | "/" => some (2,.div)
  | _ => none

private def leaf (xs : List String) (t : String) : Except String Expr := do
  if xs.contains t then return .arg (xs.idxOf t)
  unless !t.isEmpty && t.toList.all Char.isDigit do throw "unknown parameter or expression"
  let n := t.toList.foldl (fun n c => n*10 + (c.toNat - 48)) 0
  unless n < 2^256 do throw "literal outside checked range"
  return .lit n

mutual
private def parseTerm (xs : List String) (minPrec : Nat) :
    Nat → List String → Except String (Expr × List String)
  | 0, _ => .error "expression exceeds token budget"
  | _+1, [] => .error "expected expression"
  | fuel+1, t::ts => do
    let (lhs,rest) ← if t == "(" then do
        let (body, ")"::rest) ← parseTerm xs 1 fuel ts | throw "expected )"
        pure (body,rest)
      else pure (← leaf xs t,ts)
    parseTail xs minPrec fuel lhs rest
private def parseTail (xs : List String) (minPrec : Nat) :
    Nat → Expr → List String → Except String (Expr × List String)
  | 0, _, _ => .error "operator exceeds token budget"
  | _+1, lhs, [] => .ok (lhs,[])
  | fuel+1, lhs, t::ts => do
    let some (prec,b) := op t | return (lhs,t::ts)
    if prec < minPrec then return (lhs,t::ts)
    let (rhs,rest) ← parseTerm xs (prec+1) fuel ts
    parseTail xs minPrec fuel (.bin b lhs rhs) rest
end

private def signature (ts : List String) (wire : Bool) :
    Except String (String × List String × List Nat × List String) := do
  let "external"::"checked"::method::"("::rest := ts | throw "expected external checked method(...)"
  unless binder method do throw "invalid method name"
  let (names,signed,body) ← params wire 16 rest [] []
  return (method,names,signed,body)

def wireHead (ts : List String) (marker : String) (wire : Bool) :
    Except String (String × List String × List Nat × List String) := do
  let (method,names,signed,t::expr) ← signature ts wire | throw ("expected " ++ marker)
  unless t == marker do throw ("expected " ++ marker)
  return (method,names,signed,expr)

def methodHead (ts : List String) (marker : String) : Except String (String × List String × List String) := do
  let (method,names,_,expr) ← wireHead ts marker false
  return (method,names,expr)

def head (raw : List Nat) (marker : String := "=") : Except String (String × String × List String × List String) := do
  let (contract,ts) ← BinarySource.header raw
  let (method,names,expr) ← methodHead ts marker
  return (contract, method, names, expr)

def expression (names tokens : List String) : Except String (Expr × List String) :=
  parseTerm names 1 (2*tokens.length + 2) tokens

-- Immutable bindings. Substitution is exact for pure checked
-- terms when every binding is used. Bound the expanded tree as well as the
-- original bytes so chains of aliases cannot create exponential work.
private def weight : Expr → Nat
  | .bin _ x y | .test _ x y => 1 + weight x + weight y
  | _ => 1

private def substitute (i : Nat) (value : Expr) (size : Nat) : Expr → Expr × Nat × Bool
  | .arg j => if j == i then (value,size,true) else (.arg j,1,false)
  | .lit v => (.lit v,1,false)
  | .bin b x y =>
    let (x,n,l) := substitute i value size x
    let (y,m,r) := substitute i value size y
    (.bin b x y,1+n+m,l || r)
  | .test b x y =>
    let (x,n,l) := substitute i value size x
    let (y,m,r) := substitute i value size y
    (.test b x y,1+n+m,l || r)

private def bindings : Nat → List String → List String → Except String (Expr × List String)
  | _, names, "return" :: ts => do
    let (result,"}" :: rest) ← expression names ts | throw "expected end of checked body"
    return (result,rest)
  | n+1, names, "let" :: name :: "=" :: ts => do
    unless binder name && !["let","return"].contains name &&
        !names.contains name do throw "expected a fresh local binding"
    let (value,ts) ← expression names ts
    let (body,rest) ← bindings n (names ++ [name]) ts
    let (result,size,used) := substitute names.length value (weight value) body
    unless used do throw "unused local binding"
    unless size ≤ 2048 do throw "expanded expression exceeds expression budget"
    return (result,rest)
  | _, _, _ => throw "expected up to 16 let bindings followed by return"

def arithmeticBlock (names tokens : List String) : Except String (Expr × List String) :=
  bindings 16 names tokens

def formula (names : List String) : List String → Except String (Expr × List String)
  | "=" :: ts => expression names ts
  | "{" :: ts => arithmeticBlock names ts
  | _ => .error "expected = expression or a checked block"

/-- A local checked definition can use either a single expression or a block. -/
def internalRule (ts : List String) : Except String (String × List String × Expr × List String) := do
  let (name,args,_,body) ← signature ("external" :: ts) false
  let (e,rest) ← formula args body
  return (name,args,e,rest)

def parse (raw : List Nat) : Except String Source := do
  let (contract,ts) ← BinarySource.header raw
  let (method,names,_,tokens) ← signature ts false
  let (result,["}"]) ← formula names tokens | throw "expected end of contract"
  return {contract,method,names,result}

end Hence.DSL.Checked
