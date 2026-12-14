import FormalEVM.IR
import FormalEVM.EVM.Keccak

/- Candidate producer only. The proof consumes the emitted bytes and the
   original DSL expression. It does not assume the intervals are correct. -/
namespace FormalEVM.IR.Formula
open EVM

structure Plan where
  ops : Block
  low : Nat
  high : Nat
  checked : Bool
  hint : String
  -- A checked intermediate needs a proof before the ABI result bound.
  nested : Option String

def Plan.asOperand (u : Plan) : Option String :=
  if u.checked then u.nested else some s!"(Guarded.plain {u.hint})"

def guarded (ops : Block) (proof : String) : Plan :=
  ⟨ops,0,modulus-1,true,s!"(Guarded.finish {proof})",some proof⟩

def input (n : Nat) : Plan :=
  ⟨[.arg n],0,modulus-1,false,if n = 0 then "(InRange.left i)" else "(InRange.right i)",none⟩

def pair (a b : Block) :=
  if a == b && (emit a).length > 1 then a ++ [.dup 1] else a ++ b

/-- Place both operands on top of their combined validity flag.
    Omit zero flags instead of charging for a PUSH0 and an OR. -/
def operands (top next : Plan) : Block :=
  if !top.checked then next.ops ++ [.swap 1] ++ top.ops
  else if !next.checked then top.ops ++ [.swap 1] ++ next.ops ++ [.swap 1]
  else top.ops ++ next.ops ++ [.swap 1,.swap 2,.or,.swap 2]

def propagate (op : Arithmetic) (u v : Plan) : Option Plan := do
  let p ← u.asOperand
  let q ← v.asOperand
  let values := if op == .plus then operands v u else operands u v
  let test := if op == .ratio then [.dup 2,.swap 1,.div,.swap 1,.iszero]
    else (arithmetic op).drop 2
  let ops := values ++ test ++ [.swap 1,.swap 2,.or]
  match op with
  | .minus => return guarded ops s!"(Guarded.sub {p} {q})"
  | .ratio =>
    if !v.checked && 0 < v.low then
      return guarded (values ++ [.div,.swap 1]) s!"(Guarded.divPos {p} {v.hint} (by decide +kernel))"
    return guarded ops s!"(Guarded.div {p} {q})"
  | .plus => return ⟨ops,0,modulus-1,true,s!"(Guarded.add {p} {q})",none⟩
  | .times => return ⟨values ++ test ++ [.dup 5,.or],0,modulus-1,true,
      s!"(Guarded.mul {p} {q})",none⟩

def combine (op : Arithmetic) (u v : Plan) : Option Plan := do
  -- An intermediate value may legitimately exceed the ABI range and
  -- shrink later. An early revert would change the source relation.
  if u.checked || v.checked then return ← propagate op u v
  let (name,guardName,word,bounded,lo,hi) := match op with
    | .plus => ("add","checkedAdd",Op.add,true,u.low+v.low,u.high+v.high)
    | .minus => ("sub","checkedSub",Op.sub,decide (v.high ≤ u.low),u.low-v.high,u.high-v.low)
    | .times => ("mul","checkedMul",Op.mul,true,u.low*v.low,u.high*v.high)
    | .ratio => ("div","checkedDiv",Op.div,decide (0 < v.low),u.low/v.high,u.high/v.low)
  if bounded && hi < modulus then
    return ⟨pair v.ops u.ops ++ [word],lo,hi,false,
      s!"(InRange.{name} {u.hint} {v.hint} (by decide +kernel))",none⟩
  -- DIV preserves its divisor before computing the numerator. Substitute
  -- both operands at the template's actual load sites.
  let checkedOps := (arithmetic op).flatMap fun instr =>
    match instr with
    | .arg 0 => u.ops
    | .arg 1 => v.ops
    | other => [other]
  return ⟨checkedOps,0,modulus-1,true,
    s!"(InRange.{guardName} {u.hint} {v.hint})",
    if op == .minus || op == .ratio then
      some s!"(Guarded.{name} (Guarded.plain {u.hint}) (Guarded.plain {v.hint}))"
    else none⟩

def scaled (u : Plan) (k d : Nat) : Option Plan := do
  if u.high*k < modulus then
    let coefficient : Plan := ⟨[.push k],k,k,false,s!"(InRange.lit i {k} (by decide +kernel))",none⟩
    let divisor : Plan := ⟨[.push d],d,d,false,s!"(InRange.lit i {d} (by decide +kernel))",none⟩
    guard (k < modulus && d < modulus)
    return ← combine .ratio (← combine .times u coefficient) divisor
  guard (!u.checked && 0 < d && d < modulus && k < modulus &&
    k*(d-1) < modulus && u.high*k/d < modulus)
  let ops := u.ops ++ [.push d,.dup 1,.dup 3,.div,.push k,.mul,.swap 2,
    .mod,.push k,.mul,.push d,.swap 1,.div,.add]
  return ⟨ops,u.low*k/d,u.high*k/d,false,
    s!"(InRange.scale {u.hint} {k} {d} (by decide +kernel))",none⟩

/-- The remainders also need an overflow-safe carry comparison.
    For division by two, a single shift handles both high halves. -/
def sumDiv (u v : Plan) (d : Nat) : Option Plan := do
  guard (d < modulus)
  if u.high + v.high < modulus || u.checked || v.checked || d < 2 then
    let denom : Plan := ⟨[.push d],d,d,false,s!"(InRange.lit i {d} (by decide +kernel))",none⟩
    return ← combine .ratio (← combine .plus u v) denom
  let inputs := pair u.ops v.ops
  if d == 2 then
    return ⟨inputs ++ [.dup 2,.dup 2,.and,.swap 2,.xor,.push 1,.shr,.add],
      (u.low+v.low)/2,(u.high+v.high)/2,false,s!"(InRange.average {u.hint} {v.hint})",none⟩
  let ops := inputs ++ [.push d,.dup 2,.mod,.push d,.dup 4,.mod,
    .push (d-1),.sub,.lt,.push d,.dup 1,.swap 3,.div,.add,.swap 2,.div,.add]
  return ⟨ops,(u.low+v.low)/d,(u.high+v.high)/d,false,
    s!"(InRange.sumDiv {u.hint} {v.hint} {d} (by decide +kernel))",none⟩

def plan : DSL.Expr → Option Plan
  | .arg 0 => some (input 0)
  | .arg 1 => some (input 1)
  | .lit n => do
    guard (n < modulus)
    return ⟨[.push n],n,n,false,s!"(InRange.lit i {n} (by decide +kernel))",none⟩
  | .add a b => do combine .plus (← plan a) (← plan b)
  | .sub a b => do combine .minus (← plan a) (← plan b)
  | .mul a b => do combine .times (← plan a) (← plan b)
  | .div (.mul a (.lit k)) (.lit d) => do scaled (← plan a) k d
  | .div (.add a b) (.lit d) => do sumDiv (← plan a) (← plan b) d
  | .div a b => do combine .ratio (← plan a) (← plan b)
  | _ => none

/-- A late return-bound check needs the domain and overflow bits separately.
    The one-bit form is sufficient for two total operands. -/
def deferred (e : DSL.Expr) : Option (Bool × Block × String) := do
  let (op,a,b) ← match e with
    | .add a b => some (Arithmetic.plus,a,b)
    | .mul a b => some (Arithmetic.times,a,b)
    | _ => none
  let u ← plan a
  let v ← plan b
  if !u.checked && !v.checked then
    let p ← combine op u v
    guard (p.checked && p.nested.isNone)
    let proof := if op == .plus then "checkedAdd" else "checkedMul"
    return (false,p.ops,s!"(Residue.{proof} {u.hint} {v.hint})")
  let p ← u.asOperand
  let q ← v.asOperand
  let ops := (arithmetic op).drop 2
  if op == .plus then
    return (true,operands v u ++ ops,s!"(Residue.add {p} {q})")
  return (true,operands u v ++ ops ++ [.swap 2,.pop,.swap 2,.pop],s!"(Residue.mul {p} {q})")

def body (p : Plan) (selector : UInt32) : Block :=
  if p.checked then linked p.ops selector else
    let head := p.ops ++ [.push 68,.size,.lt,.value,.or,.push 0,.load,.push 224,
      .shr,.push selector.toNat,.xor,.or]
    let target := (emit head).length + 3 + (emit accept).length
    head ++ [.push target,.jumpi] ++ accept ++ reject

def propose (c : DSL.Contract) : Option (DSL.Method × Plan) := do
  let [m] := c.methods | none
  guard (c.valid && c.creation.isEmpty && c.invariants.isEmpty && c.scalars.isEmpty &&
    c.addresses.isEmpty && c.fields.isEmpty && c.relations.isEmpty)
  guard (m.mutability == .pure && m.inputs == [.uint,.uint] && m.output == .uint &&
    m.body.isEmpty)
  return (m,← plan m.result)

def compile (c : DSL.Contract) (selector : UInt32) : Option Bundle := do
  let (_,p) ← propose c
  let rt := emit (body p selector)
  guard (rt.length < 256)
  return ⟨initcode rt,rt⟩

end FormalEVM.IR.Formula
