import FormalEVM.DSL.Checked
import FormalEVM.DSL.BinarySource.Header

/-! Restricted grammar for a checked expression. Symbols resolve to the
    position of the corresponding Nat in the method's formal parameters.
    Existing pure source syntax continues to use BinarySource.parse. -/
namespace FormalEVM.DSL.Checked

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
  | fuel+1, x::":"::"Nat"::tail, names, signed => do
    unless binder x && !names.contains x do throw "expected a fresh parameter name"
    let (signed,tail) := match wire,tail with
      | true,"via"::"int128"::rest => (signed ++ [names.length],rest)
      | _,_ => (signed,tail)
    let sep::rest := tail | throw "expected , or )"
    let names := names ++ [x]
    if sep == ")" then return (names,signed,rest)
    unless sep == "," do throw "expected , or )"
    params wire fuel rest names signed
  | _, _, _, _ => .error "expected a parameter of type Nat"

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

def wireHead (ts : List String) (marker : String) (wire : Bool) :
    Except String (String × List String × List Nat × List String) := do
  let "external"::"checked"::method::"("::rest := ts | throw "expected external checked method(...)"
  unless binder method do throw "invalid method name"
  let (names,signed,t::expr) ← params wire 16 rest [] [] | throw ("expected " ++ marker)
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

def parse (raw : List Nat) : Except String Source := do
  let (contract, method, names, expr) ← head raw
  let (result,["}"]) ← expression names expr | throw "expected end of contract"
  return {contract,method,names,result}

end FormalEVM.DSL.Checked
