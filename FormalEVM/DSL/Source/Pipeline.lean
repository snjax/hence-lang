import FormalEVM.DSL.Source.Prepared

/-! Several checked iterations with ordinary expressions before, between,
    and after them. Each let binding is immutable and may be used by any
    later stage. The value selected as seed evolves only in its own iterate. -/
namespace FormalEVM.DSL.Checked

structure Stage where
  solve : Prepared
  keep : List Expr
  deriving Repr

structure Pipeline extends Source where
  stages : List Stage
  deriving Repr

def Stage.eval (s : Stage) (a : List Nat) : Option (List Nat) := do
  let ys ← gather a s.keep
  return (← s.solve.eval a) :: ys

def Pipeline.run (result : Expr) : List Stage → List Nat → Option Nat
  | [], a => result.eval a
  | s::ss, a => s.eval a >>= run result ss

def Pipeline.eval (s : Pipeline) := run s.result s.stages

end FormalEVM.DSL.Checked

namespace FormalEVM.DSL.Source.Pipeline
open Checked (expression)
open Prepared (Bindings substitute size)

private def fresh (keys : List String) (x : String) : Bool :=
  Prepared.name x && !keys.contains x

private def args (names : List String) : Bindings :=
  names.zip ((List.range names.length).map Checked.Expr.arg)

private def iteration (env : Bindings) (input : List String) (tokens : List String) :
    Except String (Checked.Prepared × List String) := do
  let "("::x::","::n::","::body := tokens | throw "expected iterate(seed, cap, expression)"
  let some seed := env.lookup x | throw "unknown seed"
  let (.lit limit,[]) ← expression [] [n] | throw "expected decimal cap"
  unless 1 ≤ limit && limit ≤ 255 do throw "expected a limit from 1 to 255"
  let (_,tail) ← expression (env.map Prod.fst) body
  let update := body.take (body.length-tail.length)
  let used := env.filter fun b => b.1 != x && update.contains b.1
  let (result,[]) ← expression (x :: used.map Prod.fst) update | throw "invalid update"
  let (epsilon,rest) ← match tail with
    | ")"::rest => pure (1,rest)
    | ","::t::")"::rest => do
      let (.lit eps,[]) ← expression [] [t] | throw "expected decimal tolerance"
      pure (eps,rest)
    | _ => throw "expected closing ) or constant tolerance"
  return ({contract := "", method := "", names := input, result, limit, epsilon,
           seed, fixed := used.map Prod.snd},rest)

private def statements : Nat → List String → List String → Bindings → List String →
    Except String (List Checked.Stage × Checked.Expr)
  | _, _, _, env, "return"::ts => do
    let (e,["}","}"]) ← expression (env.map Prod.fst) ts | throw "expected end of method"
    let result ← substitute env e
    unless size result ≤ 512 do throw "result exceeds 512 nodes"
    return ([],result)
  | k+1, keys, input, env, "let"::x::"="::ts => do
    unless fresh keys x do throw "expected a fresh local"
    match ts with
    | "iterate"::tokens =>
      let (solve,rest) ← iteration env input tokens
      unless rest.contains x do throw "unused iteration"
      -- Later statements can only read an earlier binding by its exact token.
      -- Shadowing and reserved names are forbidden, even after its last use.
      let kept := env.filter fun b => rest.contains b.1
      let names := x :: kept.map Prod.fst
      let (stages,result) ← statements k (x::keys) names (args names) rest
      return (⟨solve,kept.map Prod.snd⟩::stages,result)
    | _ =>
      let (e,rest) ← expression (env.map Prod.fst) ts
      unless rest.contains x do throw "unused checked local"
      let bound ← substitute env e
      unless size bound ≤ 512 do throw "expanded local exceeds 512 nodes"
      statements k (x::keys) input (env ++ [(x,bound)]) rest
  | _,_,_,_,_ => .error "expected a let or a return"

def parse (raw : List Nat) : Except String Checked.Pipeline := do
  let (contract,method,names,ts) ← Checked.head raw "{"
  unless names.all Prepared.name do throw "reserved parameter name"
  let (stages,result) ← statements 64 names names (args names) ts
  unless !stages.isEmpty do throw "expected an iterate binding"
  return {contract,method,names,result,stages}

end FormalEVM.DSL.Source.Pipeline
