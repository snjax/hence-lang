import ir.Code
import amm.Arithmetic

namespace IR
open AMM
open Dispatch (M)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

-- A block consumes part of the stack. The tail, memory, logs and storage
-- belong to the caller. Failure is a real revert through an explicit edge.
abbrev Stack := List Nat
abbrev Block := Stack → Option Stack

def Op.calc (op : Op) (x y : Nat) : Option Nat :=
  match op with
  | .plus => if x+y < M then some (x+y) else none
  | .minus => if x < y then none else some (x-y)
  | .times => if x*y < M then some (x*y) else none
  | .div => if y = 0 then none else some (x/y)

end IR
