import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.IR.Auto.InferSends

open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

namespace TestInferSends
structure State where
  manager : Nat
  last : Nat
  token : Nat
  other : Nat

def slots (s : State) := [s.token, s.last, s.manager, s.other]
def moved (s : State) := [s.manager, s.token, s.other, s.last]

def methods : List (Endpoint State) := api (s, msg) {
  view latest() : uint256 => s.last
  external pay(n : uint256) => do
    transfer s.token msg.sender n
    return {state := s}
  external configure(addr : address) => update s { other = addr }
  external collect(n : uint256) => do
    transferFrom s.token msg.sender msg.self n
    update s { last = n }
  external sweep(n : uint256, id : uint256) => do
    require (msg.sender = s.manager)
    transfer s.other msg.sender n
    update s { last = id }
  external deposit(id : uint256, n : uint256) => do
    require (s.manager = msg.sender)
    let next := {s with last := id}
    transferFrom next.other msg.sender msg.self n
    return {state := next}
}

def sends := infer_sends _root_.TestInferSends.methods using slots
#eval SendPlan.exportPlans sends
#guard sends == [
  ⟨"pay", 0, 0xa9059cbb, ["sender","arg0"], ["uint256"], [], none⟩,
  ⟨"collect", 0, 0x23b872dd, ["sender","self","arg0"], ["uint256"], [(1,"arg0")], none⟩,
  ⟨"sweep", 3, 0xa9059cbb, ["sender","arg0"], ["uint256","uint256"], [(1,"arg1")], some 2⟩,
  ⟨"deposit", 3, 0x23b872dd, ["sender","self","arg1"], ["uint256","uint256"], [(1,"arg0")], some 2⟩]

def relocated := infer_sends methods.reverse using moved
#guard relocated.map (·.name) == ["deposit", "sweep", "collect", "pay"]
#guard relocated.map (·.target) == [2, 2, 1, 1]
#guard relocated.map (·.writes) == [[(3,"arg0")], [(3,"arg1")], [(3,"arg0")], []]
#guard relocated.map (·.caller) == [some 0, some 0, none, none]

-- A pure record computed before sending does not perform an early write.
def staged : List (Endpoint State) := api (s, msg) {
  external record(n : uint256) => do
    let result ← (update s { last = n } : Flow (Result State))
    transfer s.other msg.sender n
    return result
}
#guard (infer_sends staged using slots) ==
  [⟨"record", 3, 0xa9059cbb, ["sender","arg0"], ["uint256"], [(1,"arg0")], none⟩]

-- Check the actual request and continuation, independently of plan inference.
def collect := methods[3].admit ⟨4, 7, 42, 71⟩ ⟨10, 11, 0⟩ [30]
def requestOk : Bool :=
  match collect with
  | .call req _ => req == ⟨42, ⟨"transferFrom", [.scalar .address, .scalar .address, .scalar .uint],
      [.scalar .bool], false⟩, [10, 11, 30]⟩
  | _ => false
def responseOk (reply : Reply) : Bool :=
  match collect with
  | .call _ resume =>
    match resume reply with
    | .done r => reply == .returned [1] && slots r.state == [42, 30, 4, 71]
    | .fail => reply != .returned [1]
    | _ => false
  | _ => false
#guard requestOk
#guard [.returned [1], .returned [], .returned [0], .returned [2], .returned [1, 0],
   .reverted, .malformed].all responseOk

def invalid : List (Endpoint State) := api (s, msg) {
  external twice(n : uint256) => do
    transfer s.token msg.sender n
    transfer s.other msg.sender n
    return {state := s}
  external untypedAddress(n : uint256) => do
    transfer s.token n n
    return {state := s}
  external transformed(n : uint256) => do
    transfer s.token msg.sender n
    update s { last = n + 1 }
  external twoWrites(n : uint256) => do
    transfer s.token msg.sender n
    update s { last = n, other = n }
  external wrongTarget(n : uint256) => do
    transfer msg.self msg.sender n
    return {state := s}
  external alteredAmount(n : uint256) => do
    transfer s.other msg.sender (n + 1)
    return {state := s}
  external wrongGuard(n : uint256) => do
    require (msg.sender ≠ s.manager)
    transfer s.token msg.sender n
    return {state := s}
  external lateGuard(n : uint256) => do
    transfer s.token msg.sender n
    require (msg.sender = s.manager)
    return {state := s}
  external wrongType(n : address) => do
    transfer s.token msg.sender n
    return {state := s}
  external unexpectedResult(n : uint256) => do
    transfer s.token msg.sender n
    return {state := s, values := [n]}
}
#guard invalid.length == 10

def ambiguous (s : State) := [s.token, s.token, s.manager, s.last, s.other]
#guard_msgs (drop info) in
#check_failure (infer_sends methods using ambiguous)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 0).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 1).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 2).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 3).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 4).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 5).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 6).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 7).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 8).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 9).take 1) using slots)

end TestInferSends
