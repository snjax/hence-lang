import FormalEVM.DSL.Check
import FormalEVM.EVM.Bytes

/- The emitter, block annotations and optimizer are outside the statement
   checked for a release. Instructions are listed in execution order. -/
namespace FormalEVM.IR
open EVM

inductive Arithmetic where
  | plus | minus | times | ratio
  deriving Repr, DecidableEq

/-- A lowered block leaves a reject flag followed by the result. A nonzero
    flag invalidates the result. No storage or calls are allowed in this block. -/
inductive Op where
  | arg (index : Nat)
  | push (value : Nat)
  | dup (depth : Nat)
  | swap (depth : Nat)
  | add | sub | mul | div | mod | lt | gt | and | xor | or | iszero | shr
  | size | value | load | store | ret | fail | jumpi | dest | copy | pop
  deriving Repr, DecidableEq

abbrev Block := List Op

def pushBytes (x : Nat) : Bytes :=
  if x = 0 then [0x5f] else
    let n := x.log2 / 8 + 1
    UInt8.ofNat (0x5f+n) :: write n x

def Op.bytes : Op → Bytes
  | .push v => pushBytes v
  | .arg n => pushBytes (4 + n*32) ++ [0x35]
  | .dup n => [UInt8.ofNat (0x7f+n)]
  | .swap n => [UInt8.ofNat (0x8f+n)]
  | .pop => [0x50]
  | .add => [1] | .mul => [2] | .sub => [3] | .div => [4] | .mod => [6]
  | .lt => [0x10] | .gt => [0x11] | .iszero => [0x15]
  | .and => [0x16] | .or => [0x17] | .xor => [0x18] | .shr => [0x1c]
  | .value => [0x34] | .load => [0x35] | .size => [0x36] | .copy => [0x39]
  | .store => [0x52] | .jumpi => [0x57] | .dest => [0x5b]
  | .ret => [0xf3] | .fail => [0xfd]

def emit (ops : Block) := ops.flatMap Op.bytes

/-- Reuse the operands already on the stack to detect wrapping. In particular,
    zero is a valid divisor for EVM DIV but never for the DSL expression. -/
def arithmetic : Arithmetic → Block
  | .plus => [.arg 0,.arg 1,.dup 2,.add,.dup 1,.swap 2,.gt]
  | .minus => [.arg 1,.arg 0,.dup 1,.swap 2,.swap 1,.sub,.dup 1,.swap 2,.lt]
  | .ratio => [.arg 1,.dup 1,.arg 0,.div,.swap 1,.iszero]
  | .times =>
    -- y, x → p, x, y → p/x, p, x, y → (p/x XOR y), p, x, y
    -- → flag, p, x, y. Multiplying by isNonzero(x) covers zero exactly.
    [.arg 1,.arg 0,.dup 2,.dup 2,.mul,.dup 2,.dup 2,.div,.dup 4,.xor,
     .dup 3,.iszero,.iszero,.mul]

def reject : Block := [.dest,.push 0,.push 0,.fail]
def accept : Block := [.push 0,.store,.push 32,.push 0,.ret]

/-- Merge all failures with identical empty revert data before the only
    conditional jump. Hoisting the arithmetic is safe only for pure blocks. -/
def linked (body : Block) (selector : UInt32) : Block :=
  let head := body ++ [.push 68,.size,.lt,.or,.value,.or,.push 0,.load,.push 224,
    .shr,.push selector.toNat,.xor,.or]
  let target := (emit head).length + 3 + (emit accept).length
  head ++ [.push target,.jumpi] ++ accept ++ reject

def runtime (op : Arithmetic) (s : UInt32) := emit (linked (arithmetic op) s)

def initcode (rt : Bytes) : Bytes :=
  let tailCode : Block := [.push 0,.copy,.push 0,.ret] ++ reject
  let body : Block := [.push rt.length,.dup 1]
  let size := 4 + (emit body).length + 2 + (emit tailCode).length
  emit ([.value,.push (size-4),.jumpi] ++ body ++ [.push size] ++ tailCode) ++ rt

def lower (m : DSL.Method) : Option Arithmetic := do
  guard (m.mutability == .pure && m.inputs == [.uint,.uint] && m.output == .uint &&
    m.body.isEmpty)
  match m.result with
  | .add (.arg 0) (.arg 1) => some .plus
  | .sub (.arg 0) (.arg 1) => some .minus
  | .mul (.arg 0) (.arg 1) => some .times
  | .div (.arg 0) (.arg 1) => some .ratio
  | _ => none

structure Bundle where
  creation : Bytes
  code : Bytes
  deriving Repr, DecidableEq

def compile (c : DSL.Contract) (selector : UInt32) : Option Bundle := do
  let [m] := c.methods | none
  guard (c.valid && c.creation.isEmpty && c.invariants.isEmpty && c.scalars.isEmpty &&
    c.addresses.isEmpty && c.fields.isEmpty && c.relations.isEmpty)
  let rt := runtime (← lower m) selector
  return ⟨initcode rt,rt⟩

end FormalEVM.IR
