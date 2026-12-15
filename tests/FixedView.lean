import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.IR.Auto.InferReads

namespace FixedView
open FormalEVM DSL.Fixed IR.Auto.Surface
open scoped DSL.Fixed

structure State where
  owner : Nat
  left : Nat
  right : Nat

def encode (s : State) := [s.owner, s.left, s.right]

def methods : List (Endpoint State) := api (s, _msg) {
  view available() : uint256 => s.left
  view manager() : address => s.owner
  view pending() : uint256 => pure s.right
  view bucket(i : uint256) : uint256 => do
    require (i < 2)
    return if i == 0 then s.left else s.right
}

def reads := infer_reads methods using encode
#guard reads.map (·.slot) == [1, 0, 2, 1]
#guard reads.map (·.count) == [none, none, none, some 2]

def State.guarded (s : State) (k : Nat) : Flow Nat := do
  require (k ≤ s.left)
  return s.left - k

-- Keep unannotated calls to Flow helpers and arithmetic under the same syntax.
def expressions : List (Endpoint State) := api (s, _msg) {
  view quote(k : uint256) : uint256 => s.guarded k
  view total() : uint256 => s.left + s.right
  view zero() : uint256 => 0
}

example : expressions = [
    query "quote" [.scalar .uint] .uint (fun s _ k => s.guarded k),
    query "total" [] .uint (fun s _ => show Flow Nat from pure (s.left + s.right)),
    query "zero" [] .uint (fun _ _ => show Flow Nat from pure 0)] := rfl

-- Neither a non-word result nor a check alone can supply the output.
#guard_msgs (drop info) in
#check_failure (api (_s, _msg) {
  view wrong() : uint256 => true
} : List (Endpoint State))

#guard_msgs (drop info) in
#check_failure (api (s, _msg) {
  view missing() : uint256 => do require (s.left > 0)
} : List (Endpoint State))

end FixedView
