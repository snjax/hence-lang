import FormalEVM.Examples.FixedVault
import FormalEVM.IR.Auto.Batch.Invariant
import FormalEVM.IR.Auto.Batch.Layout
import FormalEVM.IR.Auto.ActionTable

/-! Width inference runs at the source specification, before bytecode replay.
Each table uses the same automation with no hints about its actions. -/
namespace FixedInvariant
open FormalEVM DSL.Fixed IR.Auto Examples.FixedVault
open scoped DSL.Fixed

def noViews := infer_reads (FrameProof.pick methods []) using store
def onlyViews := infer_reads reads using store

example : Stable (Surface.Narrow noViews) methods := by verify_field_bounds noViews with []
example : Stable (FrameProof.Words store) methods := by verify_slot_bounds store
example : Stable (Surface.Narrow onlyViews) reads := by verify_field_bounds onlyViews with []
example : Stable (FrameProof.Words store) reads := by verify_slot_bounds store

-- This API is assembled with take, drop and append.
def both := infer_reads (FrameProof.pick mixed [2]) using store
example : Stable (Surface.Narrow both) mixed := by verify_field_bounds both with []
example : Stable (FrameProof.Words store) mixed := by verify_slot_bounds store

def slots := flat_slots Vault
def table : List (Endpoint Vault) := api (s, msg) {
  view boss() : address => pure s.manager
  external configure(next : address, amount : uint256) => do
    require (msg.sender = s.manager)
    pure {state := {s with manager := next, left := amount}, logs := [⟨changed,[next,amount]⟩]}
  view count() : uint256 => pure s.left
  external stamp() => do
    pure {state := {s with manager := msg.sender, deadline := msg.time}}
  external assign(n : uint256) => do
    require (n < 2^160)
    pure {state := {s with manager := n}}
}

def fields := infer_reads (FrameProof.pick table [0,2]) using slots
def safe (s : Vault) := Surface.Narrow fields s
theorem narrow : Stable safe table := by verify_field_bounds fields with [safe]
theorem words : Stable (FrameProof.Words slots) table := by verify_slot_bounds slots

-- An inclusive upper bound is one too large for the address getter.
-- The value still fits in storage.
def loose : List (Endpoint Vault) := api (s, _msg) {
  external assign(n : uint256) => do
    require (n ≤ 2^160)
    pure {state := {s with manager := n}}
}
example : Stable (FrameProof.Words slots) loose := by verify_slot_bounds slots
example : True := by
  fail_if_success
    have : Stable safe loose := by verify_field_bounds fields with [safe]
  trivial

-- The overflowing field is private, so ABI width checks alone must not
-- certify the physical encoding.
def full : List (Endpoint Vault) := api (s, _msg) {
  external grow() => do
    pure {state := {s with right := 2^256}}
}
example : Stable safe full := by verify_field_bounds fields with [safe]
example : True := by
  fail_if_success
    have : Stable (FrameProof.Words slots) full := by verify_slot_bounds slots
  trivial

#print axioms narrow
#print axioms words
end FixedInvariant
