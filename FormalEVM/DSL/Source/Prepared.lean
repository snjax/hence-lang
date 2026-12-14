import FormalEVM.DSL.Checked.Solver

/-! A strict checked solver with local expressions for its starting value
    and its immutable parameters. Only references to the chosen seed in the
    body of iterate change between steps. Aliases are bound before the loop. -/
namespace FormalEVM.DSL.Checked

def gather (xs : List Nat) : List Expr → Option (List Nat)
  | [] => some []
  | e :: es => do return (← e.eval xs) :: (← gather xs es)

structure Prepared extends Solver where
  seed : Expr
  fixed : List Expr
  deriving Repr

def Prepared.eval (s : Prepared) (a : List Nat) : Option Nat :=
  gather a (s.seed :: s.fixed) >>= s.toSolver.eval

end FormalEVM.DSL.Checked

namespace FormalEVM.DSL.Source.Prepared
open Checked (expression)

abbrev Bindings := List (String × Checked.Expr)

def substitute (env : Bindings) : Checked.Expr → Except String Checked.Expr
  | .arg k => do
    let some (_,e) := env[k]? | throw "unknown local"
    return e
  | .lit n => pure (.lit n)
  | .bin op x y => do
    return .bin op (← substitute env x) (← substitute env y)
  | .test op x y => do
    return .test op (← substitute env x) (← substitute env y)

def size : Checked.Expr → Nat
  | .bin _ x y | .test _ x y => size x + size y + 1
  | _ => 1

def name (s : String) : Bool :=
  BinarySource.identifier s && !["let","return","iterate","checked"].contains s

private def locals : Nat → Bindings → List String → Except String (Bindings × List String)
  | _, env, "return"::rest => .ok (env,rest)
  | k+1, env, "let"::x::"="::ts => do
    let keys := env.map Prod.fst
    unless name x && !keys.contains x do throw "expected a fresh local"
    let (e,rest) ← expression keys ts
    unless rest.contains x do throw "unused checked local"
    let bound ← substitute env e
    unless size bound ≤ 512 do throw "expanded local exceeds 512 nodes"
    locals k (env ++ [(x,bound)]) rest
  | _,_,_ => .error "expected a checked let or return"

def parse (raw : List Nat) : Except String Checked.Prepared := do
  let (contract,method,names,ts) ← Checked.head raw "{"
  unless names.all name do throw "reserved parameter name"
  let initial := names.zip ((List.range names.length).map Checked.Expr.arg)
  let (env, "iterate"::"("::x::","::cap::","::body) ← locals 32 initial ts
    | throw "expected return iterate(seed, cap, expression)"
  let some seed := env.lookup x | throw "unknown seed"
  let (.lit limit,[]) ← expression [] [cap] | throw "expected a decimal limit"
  unless 1 ≤ limit && limit ≤ 255 do throw "expected a limit from 1 to 255"
  let used := env.filter fun b => b.1 != x && body.contains b.1
  let (result,rest) ← expression (x :: used.map Prod.fst) body
  let epsilon ← match rest with
    | [")","}","}"] => pure 1
    | [",",t,")","}","}"] => do
      let (.lit eps,[]) ← expression [] [t] | throw "expected an absolute tolerance"
      pure eps
    | _ => throw "expected end of iteration or constant absolute tolerance"
  return {contract,method,names,result,limit,epsilon,seed,fixed := used.map Prod.snd}

end FormalEVM.DSL.Source.Prepared
