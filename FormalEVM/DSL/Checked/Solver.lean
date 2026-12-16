import FormalEVM.DSL.Checked.Source

/-! An explicit capped integer iteration. Each update uses the strict
    arithmetic of Checked.Expr. The first formal parameter is replaced
    by each successive iterate, all other parameters remain constant. -/
namespace FormalEVM.DSL.Checked

structure Solver extends Source where
  limit : Nat
  epsilon : Nat := 1
  deriving Repr

def Solver.parse (raw : List Nat) : Except String Solver := do
  let (contract, method, names, rest) ← head raw
  let "iterate"::"("::seed::","::cap::","::body := rest | throw "expected iterate(seed, cap, expression)"
  unless names.head? = some seed do throw "expected the first argument as seed"
  let (.lit limit,[]) ← expression [] [cap] | throw "expected a decimal iteration limit"
  unless 1 ≤ limit && limit ≤ 255 do throw "expected an iteration limit from 1 to 255"
  let (result,rest) ← match body with
    | "{" :: ts => arithmeticBlock names ts
    | _ => expression names body
  let epsilon ← match rest with
    | [")","}"] => pure 1
    | [",",t,")","}"] => do
      let (.lit eps,[]) ← expression [] [t] | throw "expected a decimal tolerance"
      pure eps
    | _ => throw "expected end of iteration or constant absolute tolerance"
  return {contract, method, names, result, limit, epsilon}

def iterateTo (e : Expr) (fixed : List Nat) (eps : Nat) : Nat → Nat → Option Nat
  | 0, v => some v
  | k+1, v => do
    let w ← e.eval (v :: fixed)
    if (v ≤ w+eps ∧ w ≤ v+eps) ∨ k = 0 then return w
    iterateTo e fixed eps k w

abbrev iterate (e : Expr) (fixed : List Nat) := iterateTo e fixed 1

def Solver.eval (s : Solver) : List Nat → Option Nat
  | [] => none
  | v :: xs => iterateTo s.result xs s.epsilon s.limit v

end FormalEVM.DSL.Checked
