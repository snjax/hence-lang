import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.IR.Auto.NamedStorage

/-! A local update example for the Fixed compiler. The two counters and
    deadline have no monetary meaning. The method names intentionally
    differ from the record fields and storage labels. -/
namespace FormalEVM.Examples.FixedVault

open DSL.Fixed
open scoped DSL.Fixed

structure Vault where
  manager : Nat
  left : Nat
  right : Nat
  deadline : Nat

named_storage keys, store (s : Vault) :=
  ["admin" => s.manager, "lo" => s.left, "hi" => s.right, "until" => s.deadline]

def changed : Event := ⟨"Updated",[(.scalar .address,true),(.scalar .uint,false)]⟩
def events := [changed]
def methods : List (Endpoint Vault) := api (s, msg) {
  external configure(who : address, n : uint256) => do
    require (msg.sender = s.manager)
    pure {state := {s with manager := who, left := n}, logs := [⟨changed,[who,n]⟩]}
  external adjust(a : uint256, b : uint256) => do
    require (a ≤ b)
    pure {state := {s with right := b}}
  external mark(previous : uint256) => do
    require (s.left = previous)
    pure {state := {s with left := msg.sender, right := msg.time}}
  external rotate() => do
    require (msg.sender = s.manager ∧ msg.time < s.deadline)
    pure {state := {s with left := s.right, right := s.left}}
}

def reads : List (Endpoint Vault) := api (s, _msg) {
  view current() : uint256 => pure s.left
}

def mixed := methods.take 2 ++ reads ++ methods.drop 2
def abi : Interface := ⟨[],mixed.map Endpoint.header,events⟩

end FormalEVM.Examples.FixedVault
