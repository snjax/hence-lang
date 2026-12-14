import FormalEVM.DSL.Checked.Source

/-! An explicit capped integer iteration. Each update uses the strict
    arithmetic of Checked.Expr. The first formal parameter is replaced
    by each successive iterate, all other parameters remain constant. -/
namespace FormalEVM.DSL.Checked

structure Solver extends Source where
  limit : Nat
  deriving Repr

def Solver.parse (raw : List Nat) : Except String Solver := do
  let (contract, method, names, rest) ← head raw
  let "iterate"::"("::seed::","::cap::","::body := rest | throw "expected iterate(seed, cap, expression)"
  unless names.head? = some seed do throw "expected the first argument as seed"
  let (.lit limit,[]) ← expression [] [cap] | throw "expected a decimal iteration limit"
  unless 1 ≤ limit && limit ≤ 255 do throw "expected an iteration limit from 1 to 255"
  let (result,[")","}"]) ← expression names body | throw "expected end of iteration"
  return {contract, method, names, result, limit}

def iterate (e : Expr) (fixed : List Nat) : Nat → Nat → Option Nat
  | 0, v => some v
  | k+1, v => do
    let w ← e.eval (v :: fixed)
    if (v ≤ w+1 ∧ w ≤ v+1) ∨ k = 0 then return w
    iterate e fixed k w

def Solver.eval (s : Solver) : List Nat → Option Nat
  | [] => none
  | v :: xs => iterate s.result xs s.limit v

end FormalEVM.DSL.Checked
