import FormalEVM.DSL.Source.Prepared
import FormalEVM.DSL.Checked.Selection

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
  Prepared.name x && !["pick","require"].contains x && !keys.contains x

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

/-- Statements are pure. Guards restrict the next seed or final result.
    A failing precondition has the same empty revert as checked arithmetic. -/
private abbrev Checks := List (Checked.Expr × Checked.Expr)

private def guarded (checks : Checks) (e : Checked.Expr) : Except String Checked.Expr := do
  let g := checks.foldr (fun (x,y) z => Checked.Expr.distinct x y z) e
  unless size g ≤ 512 do throw "expanded expression exceeds 512 nodes"
  return g

private def binding (env : Bindings) (ts : List String) :
    Except String (Checked.Expr × List String) := do
  let keys := env.map Prod.fst
  let "pick"::"("::tokens := ts | return ← expression keys ts
  let (i,","::as) ← expression keys tokens | throw "expected index and three alternatives"
  let (a,","::bs) ← expression keys as | throw "expected first alternative"
  let (b,","::cs) ← expression keys bs | throw "expected second alternative"
  let (c,")"::rest) ← expression keys cs | throw "expected last alternative and )"
  return (.pick i a b c,rest)

private def statements : Nat → List String → List String → Bindings → Checks → List String →
    Except String (List Checked.Stage × Checked.Expr)
  | _, _, _, env, checks, "return"::ts => do
    let (e,["}","}"]) ← expression (env.map Prod.fst) ts | throw "expected end of method"
    let result ← guarded checks (← substitute env e)
    return ([],result)
  | k+1, keys, input, env, checks, "require"::ts => do
    let names := env.map Prod.fst
    let (a,"!="::bs) ← expression names ts | throw "expected require a != b"
    let (b,rest) ← expression names bs
    let check := (← substitute env a, ← substitute env b)
    statements k keys input env (check::checks) rest
  | k+1, keys, input, env, checks, "let"::x::"="::ts => do
    unless fresh keys x do throw "expected a fresh local"
    match ts with
    | "iterate"::tokens =>
      let (plan,rest) ← iteration env input tokens
      let solve := {plan with seed := ← guarded checks plan.seed}
      unless rest.contains x do throw "unused iteration"
      -- Later statements can only read an earlier binding by its exact token.
      -- Shadowing and reserved names are forbidden, even after its last use.
      let kept := env.filter fun b => rest.contains b.1
      let names := x :: kept.map Prod.fst
      let (stages,result) ← statements k (x::keys) names (args names) [] rest
      return (⟨solve,kept.map Prod.snd⟩::stages,result)
    | _ =>
      let (e,rest) ← binding env ts
      unless rest.contains x do throw "unused checked local"
      let bound ← substitute env e
      unless size bound ≤ 512 do throw "expanded local exceeds 512 nodes"
      statements k (x::keys) input (env ++ [(x,bound)]) checks rest
  | _,_,_,_,_,_ => .error "expected a let, require or return"

def parse (raw : List Nat) : Except String Checked.Pipeline := do
  let (contract,method,names,ts) ← Checked.head raw "{"
  unless names.all (fresh []) do throw "reserved parameter name"
  let (stages,result) ← statements 64 names names (args names) [] ts
  unless !stages.isEmpty do throw "expected an iterate binding"
  return {contract,method,names,result,stages}

end FormalEVM.DSL.Source.Pipeline
