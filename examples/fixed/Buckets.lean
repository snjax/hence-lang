import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.DSL.Checked

/-! Parallel assignments and partial arithmetic in one API.
    python3 scripts/fixed_views.py build examples/fixed/Buckets.lean .work/Buckets
    python3 scripts/fixed_views.py verify examples/fixed/Buckets.lean .work/Buckets -/
namespace Buckets
open FormalEVM DSL.Fixed
open scoped DSL.Fixed

structure State where
  manager : Nat
  left : Nat
  right : Nat := 0
  reserve : Nat := 0

invariant (s) := s.left + s.right + s.reserve = 1000000

def updated : Event := ⟨"Updated", [(.scalar .address, true), (.scalar .uint, false)]⟩
def events := [updated]

def init : Constructor State :=
  creation (msg) () => return {manager := msg.sender, left := 1000000}

def methods : List (Endpoint State) := api (s, msg) {
  view manager() : address => pure s.manager
  external rotateLeft() => do
    require (s.manager = msg.sender)
    pure {state := {s with left := s.right, right := s.reserve, reserve := s.left}}
  external appoint(next : address) => do
    require (s.manager = msg.sender)
    pure {state := {s with manager := next}, logs := [⟨updated,[next,s.right]⟩]}
  view available() : uint256 => pure s.left
  external rotateRight() => do
    require (msg.sender = s.manager)
    pure {state := {s with left := s.reserve, right := s.left, reserve := s.right},
          logs := [⟨updated,[msg.sender,s.right]⟩]}
  external move(amount : uint256) => do
    require (msg.sender = s.manager)
    let debit ← DSL.Checked.sub s.left amount
    let credit ← DSL.Checked.add s.right amount
    pure {state := {s with left := debit, right := credit}, logs := [⟨updated,[msg.sender,credit]⟩]}
  view pending() : uint256 => pure s.right
}

end Buckets
