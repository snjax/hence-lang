import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.DSL.Fixed.Send
import FormalEVM.IR.Auto.InferKernel

namespace TestInferKernelRows
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

structure Book where
  original : Nat
  increment : Nat
  value : Nat

def cells (s : Book) := [s.increment,s.value,s.original]
def shifted (s : Book) := [s.original,s.increment,s.value]
def advance (n delta : Nat) := DSL.Checked.add n delta
def Book.next (s : Book) := advance s.original s.increment
def changed : Event := ⟨"Changed",[(.scalar .uint,false)]⟩

-- All the logged transitions share the same event, including two unrelated
-- ones. Only the direct query and actions with the same symbolic operands fit.
def methods : List (Endpoint Book) := api (s, msg) {
  external reset() => do
    let x ← s.next
    pure {state := {s with value := x}, logs := [⟨changed,[x]⟩]}
  view peek() : uint256 => do return ← s.next
  external reversed() => do
    let x ← advance s.increment s.original
    pure {state := {s with value := x}, logs := [⟨changed,[x]⟩]}
  view rounded() : uint256 => do return (← s.next) + 1
  external updateLimit(target : uint256) => do
    let x ← advance s.original s.increment
    if x ≤ target then require (target ≤ (← DSL.Checked.mul x 7))
    else require (x ≤ (← DSL.Checked.mul target 7))
    pure {state := {s with original := x, value := target}, logs := [⟨changed,[target]⟩]}
  external replace(n : uint256) => do
    pure {state := {s with value := n}, logs := [⟨changed,[n]⟩]}
  external send() => do
    let x ← s.next
    transfer s.original msg.sender x
    pure {state := {s with value := x}}
}

def rows := infer_kernel_rows methods using cells with_fn advance
def backwards := infer_kernel_rows methods.reverse using shifted with_fn advance
#guard rows.queries == [1]
#guard rows.branching == [4]
#guard rows.straight == [0]
#guard backwards.queries == [5]
#guard backwards.branching == [2]
#guard backwards.straight == [6]
#guard rows.plan.view.name == "peek"
#guard rows.plan.operands == [.slot 2, .slot 0]
#guard backwards.plan.operands == [.slot 0, .slot 1]
#guard rows.plan.uses.map (·.post.header.name) == ["updateLimit","reset"]
#guard backwards.plan.uses.map (·.post.header.name) == ["updateLimit","reset"]
#guard backwards.plan.uses.map (·.post.writes) ==
  [[(0,.temp 0),(2,.arg 0)],[(2,.temp 0)]]

-- Pass computed indices through the same explicit lowering path as literals.
def explicitPlan := infer_kernel methods.reverse
  selecting (backwards.queries ++ backwards.branching ++ backwards.straight)
  using shifted with_fn advance
#guard explicitPlan.view.name == backwards.plan.view.name
#guard explicitPlan.operands == backwards.plan.operands
#guard explicitPlan.uses.map (·.post.writes) == backwards.plan.uses.map (·.post.writes)
#check_failure (infer_kernel (methods.take 1) selecting backwards.queries using cells with_fn advance)

-- The strict compiler must reject explicit mismatches. Discovery cannot
-- choose a canonical query from an absent or ambiguous interface.
#check_failure (infer_kernel methods selecting [1,2] using cells with_fn advance)
#check_failure (infer_kernel methods selecting [1,6] using cells with_fn advance)
#check_failure (infer_kernel_rows (methods.drop 2) using cells with_fn advance)
#check_failure (infer_kernel_rows (methods ++ methods) using cells with_fn advance)

end TestInferKernelRows
