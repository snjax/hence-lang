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

def input (n : Nat) : Plan :=
  ⟨[.arg n],0,modulus-1,false,if n = 0 then "(InRange.left i)" else "(InRange.right i)"⟩

def pair (a b : Block) :=
  if a == b && (emit a).length > 1 then a ++ [.dup 1] else a ++ b

def combine (op : Arithmetic) (u v : Plan) : Option Plan := do
  -- An intermediate value may legitimately exceed the ABI range and
  -- shrink later. An early revert would change the source relation.
  guard (!u.checked && !v.checked)
  let (name,guardName,word,bounded,lo,hi) := match op with
    | .plus => ("add","checkedAdd",Op.add,true,u.low+v.low,u.high+v.high)
    | .minus => ("sub","checkedSub",Op.sub,decide (v.high ≤ u.low),u.low-v.high,u.high-v.low)
    | .times => ("mul","checkedMul",Op.mul,true,u.low*v.low,u.high*v.high)
    | .ratio => ("div","checkedDiv",Op.div,decide (0 < v.low),u.low/v.high,u.high/v.low)
  if bounded && hi < modulus then
    return ⟨pair v.ops u.ops ++ [word],lo,hi,false,
      s!"(InRange.{name} {u.hint} {v.hint} (by decide +kernel))"⟩
  -- DIV preserves its divisor before computing the numerator. Substitute
  -- both operands at the template's actual load sites.
  let checkedOps := (arithmetic op).flatMap fun instr =>
    match instr with
    | .arg 0 => u.ops
    | .arg 1 => v.ops
    | other => [other]
  return ⟨checkedOps,0,modulus-1,true,
    s!"(InRange.{guardName} {u.hint} {v.hint})"⟩

def scaled (u : Plan) (k d : Nat) : Option Plan := do
  if u.high*k < modulus then
    let coefficient : Plan := ⟨[.push k],k,k,false,s!"(InRange.lit i {k} (by decide +kernel))"⟩
    let divisor : Plan := ⟨[.push d],d,d,false,s!"(InRange.lit i {d} (by decide +kernel))"⟩
    guard (k < modulus && d < modulus)
    return ← combine .ratio (← combine .times u coefficient) divisor
  guard (!u.checked && 0 < d && d < modulus && k < modulus &&
    k*(d-1) < modulus && u.high*k/d < modulus)
  let ops := u.ops ++ [.push d,.dup 1,.dup 3,.div,.push k,.mul,.swap 2,
    .mod,.push k,.mul,.push d,.swap 1,.div,.add]
  return ⟨ops,u.low*k/d,u.high*k/d,false,
    s!"(InRange.scale {u.hint} {k} {d} (by decide +kernel))"⟩

def plan : DSL.Expr → Option Plan
  | .arg 0 => some (input 0)
  | .arg 1 => some (input 1)
  | .lit n => do
    guard (n < modulus)
    return ⟨[.push n],n,n,false,s!"(InRange.lit i {n} (by decide +kernel))"⟩
  | .add a b => do combine .plus (← plan a) (← plan b)
  | .sub a b => do combine .minus (← plan a) (← plan b)
  | .mul a b => do combine .times (← plan a) (← plan b)
  | .div (.mul a (.lit k)) (.lit d) => do scaled (← plan a) k d
  | .div a b => do combine .ratio (← plan a) (← plan b)
  | _ => none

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
