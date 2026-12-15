import FormalEVM.DSL.Fixed.Send
import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.IR.Auto.InferUpdates

namespace TestInferLocalRows
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

structure Book where
  counter : Nat
  asset : Nat
def storage (s : Book) := [s.asset,s.counter]
def change : Event := ⟨"NewTotal",[(.scalar .uint,false)]⟩

def methods : List (Endpoint Book) := api (s, msg) {
  external set(n : uint256) => do
    require (s.counter ≤ n)
    pure {state := {s with counter := n}}
  view current() : uint256 => s.counter
  external setWithLog(n : uint256) => do
    pure {state := {s with counter := n}, logs := [⟨change,[n]⟩]}
  external pay(n : uint256) => do
    transfer s.asset msg.sender n
    pure {state := {s with counter := n}}
  external step(n : uint256) => do
    let t ← DSL.Checked.add s.counter n
    pure {state := {s with counter := t}}
  external reduce(n : uint256) => do
    let t ← DSL.Checked.sub s.counter n
    pure {state := {s with counter := t}, logs := [⟨change,[t]⟩]}
}

def rows := infer_local_rows methods using storage
def backwards := infer_local_rows methods.reverse using storage
#guard rows.indices .write == [0]
#guard rows.indices .event == [2]
#guard rows.indices .guarded == [4,5]
#guard backwards.indices .guarded == [0,1]
#guard backwards.indices .event == [3]
#guard backwards.indices .write == [5]
#guard backwards.plans.map (·.header.name) == ["reduce","step","setWithLog","set"]

-- Strict selection must never silently drop a payment.
#check_failure (infer_updates methods selecting [3] using storage)

end TestInferLocalRows
