import tests.FixedMintAfterCall
import FormalEVM.IR.Auto.Batch.AddressLayout
import FormalEVM.IR.Auto.InferSends

open FormalEVM DSL.Fixed IR.Auto Batch FixedMintAfterCall
open scoped DSL.Fixed

namespace TestInferSendBook
def scalarSlots := address_prefix FixedMintAfterCall.State
def accountBase := address_field FixedMintAfterCall.State

def sends := infer_sends methods using scalarSlots with_book accountBase
def effects := infer_send_updates methods using scalarSlots with_book accountBase
#guard sends == [⟨"mint", 0, 0x23b872dd, ["sender","self","arg0"], ["uint256"], [], none, [], []⟩]
#guard effects.map (·.2.tests) == [[.add (.slot 2) (.arg 0), .add (.slot 1) (.arg 0)]]
#guard effects.map (·.2.writes) == [[(1, .temp 1), (2, .temp 0)]]
#guard effects.map Prod.fst == [[]]

def fixture : State := ⟨37, 20, fun owner => if owner = 8 then 13 else 7⟩
#guard scalarSlots fixture == [37, 20]
#guard accountBase fixture 8 == 13
#guard (infer_call_interfaces methods using scalarSlots with_book accountBase).map Header.canonical ==
  ["transferFrom(address,address,uint256)"]
#guard (infer_call_groups methods using scalarSlots with_book accountBase).map (·.map Header.name) ==
  [["transferFrom"]]
#guard (infer_call_targets methods using scalarSlots with_book accountBase at fixture) == [37]

-- Keep the scalar order, irrespective of the book's position. Only the
-- post-call plan sees the caller cell, including for direct assignments.
structure Pool where
  total : Nat
  credit : Nat → Nat
  manager : Nat
  asset : Nat

def poolSlots := address_prefix Pool
def credit := address_field Pool
def actions : List (Endpoint Pool) := api (s, msg) {
  external store(n : uint256) => do
    transfer s.asset msg.sender n
    update s { credit[msg.sender] = n }
  external burn(n : uint256) => do
    require (0 < n)
    transfer s.asset msg.sender n
    update s { total -= n, credit[msg.sender] -= n }
  external measured(n : uint256) => do
    let x ← readWord s.asset "balanceOf" [msg.self]
    transfer s.asset msg.sender n
    update s { credit[msg.sender] += x }
  external remember(n : uint256) => do
    transfer s.asset msg.sender n
    update s { total = n }
}
def poolEffects := infer_send_updates actions using poolSlots with_book credit
#guard (infer_sends actions using poolSlots with_book credit).map (·.target) == [2, 2, 2, 2]
#guard poolEffects.map Prod.fst == [[], [.lt (.lit 0) (.arg 0)], [], []]
#guard poolEffects.map (·.2.tests) == [
  [], [.sub (.slot 0) (.arg 0), .sub (.slot 3) (.arg 0)], [.add (.slot 3) (.temp 0)], []]
#guard poolEffects.map (·.2.writes) ==
  [[(3,.arg 0)], [(0,.temp 0),(3,.temp 1)], [(3,.temp 1)], [(0,.arg 0)]]

structure NoBook where
  total : Nat
structure TwoBooks where
  x : Nat → Nat
  y : Nat → Nat
structure PairBook where
  x : Nat → Nat → Nat
#guard_msgs (drop info) in
#check_failure (address_prefix NoBook)
#guard_msgs (drop info) in
#check_failure (address_field TwoBooks)
#guard_msgs (drop info) in
#check_failure (address_prefix PairBook)
#guard_msgs (drop info) in
#check_failure (infer_send_updates methods using scalarSlots)

def invalid : List (Endpoint Pool) := api (s, msg) {
  external wrongKey(dst : address, n : uint256) => do
    transfer s.asset msg.sender n
    update s { credit[dst] = n }
  external wrongFrame(n : uint256) => do
    transfer s.asset msg.sender n
    return {state := {s with credit := fun a => if a = msg.sender then n else 0}}
  external wrongSource(n : uint256) => do
    transfer s.asset msg.sender n
    update s { credit[msg.sender] = s.credit msg.self }
  external clear(n : uint256) => do
    transfer s.asset msg.sender n
    return {state := {s with credit := fun _ => n}}
  external before(n : uint256) => do
    require (n ≤ s.credit msg.sender)
    transfer s.asset msg.sender n
    update s { credit[msg.sender] -= n }
}
#guard_msgs (drop info) in
#check_failure (infer_sends (invalid.take 1) using poolSlots with_book credit)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 1).take 1) using poolSlots with_book credit)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 2).take 1) using poolSlots with_book credit)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 3).take 1) using poolSlots with_book credit)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 4).take 1) using poolSlots with_book credit)

end TestInferSendBook
