import FormalEVM.DSL.Checked.Source

/-! An explicit capped integer iteration. Each update uses the strict
    arithmetic of Checked.Expr. The first formal parameter is replaced
    by each successive iterate, all other parameters remain constant. -/
namespace FormalEVM.DSL.Checked

structure Solver extends Source where
  limit : Nat
  epsilon : Nat := 1
  deriving Repr

-- Immutable per-iteration bindings. Substitution is exact for pure checked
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

private def block : Nat → List String → List String → Except String (Expr × List String)
  | _, names, "return" :: ts => do
    let (result,"}" :: rest) ← expression names ts | throw "expected end of iteration body"
    return (result,rest)
  | n+1, names, "let" :: name :: "=" :: ts => do
    unless BinarySource.identifier name && !["let","return","checked"].contains name &&
        !names.contains name do throw "expected a fresh iteration binding"
    let (value,ts) ← expression names ts
    let (body,rest) ← block n (names ++ [name]) ts
    let (result,size,used) := substitute names.length value (weight value) body
    unless used do throw "unused iteration binding"
    unless size ≤ 2048 do throw "expanded iteration exceeds expression budget"
    return (result,rest)
  | _, _, _ => throw "expected up to 16 let bindings followed by return"

def Solver.parse (raw : List Nat) : Except String Solver := do
  let (contract, method, names, rest) ← head raw
  let "iterate"::"("::seed::","::cap::","::body := rest | throw "expected iterate(seed, cap, expression)"
  unless names.head? = some seed do throw "expected the first argument as seed"
  let (.lit limit,[]) ← expression [] [cap] | throw "expected a decimal iteration limit"
  unless 1 ≤ limit && limit ≤ 255 do throw "expected an iteration limit from 1 to 255"
  let (result,rest) ← match body with
    | "{" :: ts => block 16 names ts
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
