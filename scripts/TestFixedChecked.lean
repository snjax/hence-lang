import FormalEVM.DSL.Fixed.CheckedMath
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.IR.Auto.InferUpdates

open FormalEVM DSL.Fixed DSL.Fixed.Concise

namespace TestFixedChecked

structure Reserves where
  x : Nat
  y : Nat

def quote (s : Reserves) (dx : Nat) : Flow (Nat × Nat) := do
  let nextX ← checked (s.x + dx)
  let dy ← checked (dx * s.y / nextX)
  let nextY ← checked (s.y - dy)
  return (nextX, nextY)

def explicitQuote (s : Reserves) (dx : Nat) : Flow (Nat × Nat) := do
  let nextX ← DSL.Checked.add s.x dx
  let numerator ← DSL.Checked.mul dx s.y
  let dy ← DSL.Checked.div numerator nextX
  let nextY ← DSL.Checked.sub s.y dy
  return (nextX, nextY)

example : quote = explicitQuote := rfl

-- Check the syntactic shape seen by infer_updates independently of reduction.
open Lean Meta in
run_meta do
  let term := (← getConstInfo ``quote).value!
  lambdaTelescope term fun _ body => do
    let mut rest := body
    for op in [``DSL.Checked.add, ``DSL.Checked.mul, ``DSL.Checked.div, ``DSL.Checked.sub] do
      let bind := rest.consumeMData
      unless bind.isAppOf ``Bind.bind do throwError "expected a separate bind for {op}"
      let act := bind.appFn!.appArg!.consumeMData
      unless act.isAppOf ``liftM && act.appArg!.consumeMData.isAppOfArity op 2 do
        throwError "expected a direct liftM of {op}"
      rest := bind.appArg!.consumeMData.bindingBody!
    unless rest.consumeMData.isAppOf ``Pure.pure do throwError "unexpected trailing binds"

contract Change (s, _msg) {
  state total, used : Nat
  external adjust(n : uint256) => do
    let total ← checked ((s.total + n) - (s.used + 1))
    update s {total = total}
}

def slots (s : Change.State) := [s.used, s.total]
def plans := infer_updates Change.methods using slots
#guard match plans with
  | [{tests := [.add (.slot 1) (.arg 0), .add (.slot 0) (.lit 1), .sub (.temp 0) (.temp 1)],
      writes := [(1, .temp 2)], ..}] => true
  | _ => false

def arithmetic (x y z : Nat) : Option Nat := do
  let n ← checked (x + y * z - 1)
  return n

#guard arithmetic 10 3 5 == some 24
#guard arithmetic 0 0 0 == none
#guard arithmetic (2^256 - 1) 1 1 == none
#guard (quote ⟨8, 100⟩ 2) matches (.done (10, 80))
#guard (quote ⟨0, 100⟩ 0) matches .fail
#guard (quote ⟨1, 2^255⟩ 2) matches .fail

-- No unchecked arithmetic hidden behind opaque function calls or operators.
#guard_msgs (drop info) in
#check_failure (do let n ← checked (3 + Nat.succ (1 - 2)); pure n : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let n ← checked (4 * (5 % 2)); pure n : Flow Nat)
#guard_msgs (drop info) in
#check_failure (do let n ← checked (5); pure n : Flow Nat)

-- Ordinary Nat operations and the name checked remain available outside the binding.
def checked (x : Nat) := x + 1
#guard checked (3 - 5) == 1
#guard checked (2^256) == 2^256 + 1

end TestFixedChecked
