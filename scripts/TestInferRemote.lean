import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.IR.Auto.InferRemote
import FormalEVM.IR.Auto.Interfaces

open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

namespace TestInferRemote
structure State where
  token : Nat
  amount : Nat
  oracle : Nat
  cached : Nat

def slots (s : State) := [s.amount, s.token, s.cached, s.oracle]
def moved (s : State) := [s.oracle, s.cached, s.token, s.amount]

def methods : List (Endpoint State) := api (s, msg) {
  view current() : uint256 => s.amount
  view live() : uint256 => readWord s.token "balanceOf" [msg.self]
  external configure(addr : address) => update s { oracle = addr }
  external sync() => do
    let x ← readWord s.oracle "price" []
    update s { amount = x }
  view mine() : uint256 => readWord s.token "balanceOf" [msg.sender]
  external pull() => do
    let n ← readWord s.oracle "score" [msg.sender]
    update s { cached = n }
  view cached() : uint256 => s.cached
}

def remotes := infer_remotes methods using slots
#eval RemotePlan.exportPlans remotes
#guard remotes == [
  ⟨"live", 1, 0x70a08231, ["self"], none, []⟩,
  ⟨"sync", 3, EVM.methodID "price()", [], some 0, []⟩,
  ⟨"mine", 1, 0x70a08231, ["sender"], none, []⟩,
  ⟨"pull", 3, EVM.methodID "score(address)", ["sender"], some 2, []⟩]

def relocated := infer_remotes methods.reverse using moved
#guard relocated.map (·.name) == ["pull", "mine", "sync", "live"]
#guard relocated.map (·.target) == [0, 2, 0, 2]
#guard relocated.map (·.output) == [some 1, none, some 3, none]

def localMethods : List (Endpoint State) := api (s, _msg) {
  view funds() : uint256 => s.amount
  external clear() => update s { cached = 0 }
}
#guard (infer_remotes localMethods using slots).isEmpty
#guard (infer_interfaces localMethods using slots).isEmpty
#guard (infer_targets localMethods using slots at ⟨0, 0, 0, 0⟩).isEmpty

-- A second layout mixes local endpoints with two peers and repeated signatures.
def reads : List (Endpoint State) := api (s, msg) {
  view nowStored() : uint256 => s.cached
  external refresh() => do
    let n ← readWord s.oracle "price" []
    update s { cached = n }
  view available() : uint256 => readWord s.token "balanceOf" [msg.sender]
  external clear() => update s { amount = 0 }
  view pool() : uint256 => readWord s.token "balanceOf" [msg.self]
}

def peerTargets (s : State) := infer_targets reads using moved at s
def peerMethods := infer_interfaces reads using moved
#guard peerTargets ⟨17, 2, 29, 3⟩ == [29, 17, 17]
#guard (infer_targets reads using slots at ⟨17, 17, 29, 29⟩) == [29, 17, 17]
#guard peerMethods.map Header.canonical == ["price()", "balanceOf(address)", "balanceOf(address)"]
#guard (infer_remotes reads using moved).map (·.tag) ==
  peerMethods.map (fun h => EVM.methodID h.canonical)

example : FixedPeers peerTargets reads ∧ Interfaces peerMethods reads := by
  verify_interfaces reads with peerTargets and peerMethods [readWord] [readWord]

-- Recognition does not imply stability. The local configure action changes
-- an address reachable through sync and pull.
def configurableTargets (s : State) := infer_targets methods using slots at s
def configurableMethods := infer_interfaces methods using slots
example : True := by
  fail_if_success
    have unstable : FixedPeers configurableTargets methods ∧ Interfaces configurableMethods methods := by
      verify_interfaces methods with configurableTargets and configurableMethods [readWord] [readWord]
  trivial

-- No remote may be mistaken for a local, no output projected by accident.
def ambiguous (s : State) := [s.token, s.token, s.cached, s.amount, s.oracle]
#guard_msgs (drop info) in
#check_failure (infer_remotes methods using ambiguous)
#guard_msgs (drop info) in
#check_failure (infer_interfaces methods using ambiguous)
#guard_msgs (drop info) in
#check_failure (infer_targets methods using ambiguous at ⟨0, 0, 0, 0⟩)

def allowance : List (Endpoint State) := api (s, msg) {
  view first() : uint256 => readWord s.token "allowance" [msg.sender, msg.self]
  external second() => do
    let n ← readWord s.token "allowance" [msg.self, msg.sender]
    update s { cached = n }
}
#guard (infer_remotes allowance using slots) == [
  ⟨"first", 1, 0xdd62ed3e, ["sender", "self"], none, []⟩,
  ⟨"second", 1, 0xdd62ed3e, ["self", "sender"], some 2, []⟩]
#guard (infer_interfaces allowance using slots).map Header.canonical ==
  ["allowance(address,address)", "allowance(address,address)"]

def forwarded : List (Endpoint State) := api (s, msg) {
  view price(owner : address, spender : address) : uint256 =>
    readWord s.oracle "allowance" [spender, owner, spender]
  external sync(owner : address) => do
    let n ← readWord s.token "allowance" [owner, msg.self]
    update s { cached = n }
}
#guard (infer_remotes forwarded using slots).map (·.args) ==
  [["arg1","arg0","arg1"],["arg0","self"]]

-- A single parameter can occupy multiple positions. Context and explicit
-- address inputs remain addresses even when an adjacent input is a full word.
def mixed : List (Endpoint State) := api (s, msg) {
  view quote(account : address, n : uint256) : uint256 =>
    readTypedWord s.oracle "quote" [n : uint256, account : address, n : uint256]
  external save(n : uint256, account : address) => do
    let x ← readTypedWord s.oracle "quote" [n : uint256, account : address, msg.sender : address]
    update s { cached = x }
  view raw(n : uint256) : uint256 =>
    readWord s.oracle "quote" [n, msg.self] [.scalar .uint, .scalar .address]
}
def mixedTargets (s : State) := infer_targets mixed using slots at s
def mixedHeaders := infer_interfaces mixed using slots
#guard mixedHeaders.map Header.canonical ==
  ["quote(uint256,address,uint256)", "quote(uint256,address,address)", "quote(uint256,address)"]
#guard (infer_remotes mixed using slots).map (·.types) ==
  [["address","uint256"],["uint256","address"],["uint256"]]
#guard (infer_remotes mixed using slots).map (·.args) ==
  [["arg1","arg0","arg1"],["arg0","arg1","sender"],["arg0","self"]]
example : FixedPeers mixedTargets mixed ∧ Interfaces mixedHeaders mixed := by
  verify_interfaces mixed with mixedTargets and mixedHeaders [readWord] [readWord]

def invalid : List (Endpoint State) := api (s, msg) {
  view wideParam(who : uint256) : uint256 => readWord s.token "balanceOf" [who]
  view wrongTarget() : uint256 => readWord msg.sender "funds" []
  view wrongArgs() : uint256 => readWord s.token "ownerOf" [s.amount]
  view badArgument() : uint256 => readWord s.token "allowance" [msg.sender, s.amount]
  view wrongType() : address => readWord s.oracle "admin" []
  external transformed() => do
    let n ← readWord s.token "supply" []
    update s { amount = n + 1 }
  external duplicate() => do
    let n ← readWord s.oracle "price" []
    update s { amount = n, cached = n }
  external dropped() => do
    let _ ← readWord s.token "supply" []
    update s { amount = 0 }
  view narrow(who : address) : uint256 =>
    readTypedWord s.oracle "quote" [who : uint256]
  view badContext() : uint256 =>
    readTypedWord s.oracle "quote" [msg.self : uint256]
  view incorrect(n : uint256) : uint256 =>
    readWord s.oracle "quote" [n] []
  view unsupported(flag : bool) : uint256 =>
    readTypedWord s.oracle "quote" [msg.sender : address]
}
#guard invalid.length == 12

#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 0).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 1).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 2).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 3).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 4).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 5).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 6).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 7).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 8).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 9).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 10).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((invalid.drop 11).take 1) using slots)
end TestInferRemote
