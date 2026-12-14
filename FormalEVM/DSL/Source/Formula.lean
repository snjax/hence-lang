import FormalEVM.DSL.Core

/- Internal arithmetic formulas disappear during parsing. Their formal
   indices belong to the declaration. Arguments belong to the call site.
   Substitution is simultaneous and never descends into a replacement. -/
namespace FormalEVM.DSL.Source

structure Formula where
  arity : Nat
  body : Expr

namespace Formula

/-- Traverse even shared subterms per occurrence. Threading a remaining
    budget bounds the work for doubling chains before building a tree
    for the checker, JSON export or code generator. -/
private def budget (n : Nat) (e : Expr) : Option Nat := do
  if n == 0 then none else
    match e with
    | .field _ x => budget (n-1) x
    | .add x y | .sub x y | .mul x y | .div x y | .relation _ x y
    | .eq x y | .ne x y | .lt x y | .le x y | .boundary _ x y =>
      budget (← budget (n-1) x) y
    | _ => some (n-1)
termination_by structural e

private def bounded (e : Expr) : Except String Expr := do
  unless (budget 1024 e).isSome do throw "expanded formula exceeds 1024 nodes"
  return e

/-- A formal cannot silently drop a partial argument such as x/d. -/
private def parameters : Expr → Except String (List Nat)
  | .arg i => .ok [i]
  | .lit _ | .scalar _ => .ok []
  | .add x y | .sub x y | .mul x y | .div x y => do
    return (← parameters x) ++ (← parameters y)
  | _ => .error "expected scalar arithmetic in formula body"

def declare (arity : Nat) (body : Expr) : Except String Formula := do
  let used ← parameters (← bounded body)
  unless (List.range arity).all used.contains do throw "unused formula parameter"
  return ⟨arity,body⟩

private def substitute (args : List Expr) : Expr → Except String Expr
  | .arg i =>
    match args[i]? with
    | some e => .ok e
    | none => .error "unbound formula argument"
  | .lit n => .ok (.lit n)
  | .scalar k => .ok (.scalar k)
  | .add x y => return .add (← substitute args x) (← substitute args y)
  | .sub x y => return .sub (← substitute args x) (← substitute args y)
  | .mul x y => return .mul (← substitute args x) (← substitute args y)
  | .div x y => return .div (← substitute args x) (← substitute args y)
  | _ => .error "expected scalar arithmetic in formula body"

def expand (f : Formula) (args : List Expr) : Except String Expr := do
  unless args.length == f.arity do throw "wrong formula arity"
  bounded (← substitute args f.body)

end Formula
end FormalEVM.DSL.Source
