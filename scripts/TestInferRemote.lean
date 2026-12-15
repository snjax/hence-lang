import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.IR.Auto.InferRemote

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
  ⟨"live", 1, 0x70a08231, ["self"], none⟩,
  ⟨"sync", 3, EVM.methodID "price()", [], some 0⟩,
  ⟨"mine", 1, 0x70a08231, ["sender"], none⟩,
  ⟨"pull", 3, EVM.methodID "score(address)", ["sender"], some 2⟩]

def relocated := infer_remotes methods.reverse using moved
#guard relocated.map (·.name) == ["pull", "mine", "sync", "live"]
#guard relocated.map (·.target) == [0, 2, 0, 2]
#guard relocated.map (·.output) == [some 1, none, some 3, none]

def localMethods : List (Endpoint State) := api (s, _msg) {
  view funds() : uint256 => s.amount
  external clear() => update s { cached = 0 }
}
#guard (infer_remotes localMethods using slots).isEmpty

-- No remote may be mistaken for a local, no output projected by accident.
def ambiguous (s : State) := [s.token, s.token, s.cached, s.amount, s.oracle]
#guard_msgs (drop info) in
#check_failure (infer_remotes methods using ambiguous)

def invalid : List (Endpoint State) := api (s, msg) {
  view addressParam(who : address) : uint256 => readWord s.token "balanceOf" [who]
  view wrongTarget() : uint256 => readWord msg.sender "funds" []
  view wrongArgs() : uint256 => readWord s.token "ownerOf" [s.amount]
  view tooMany() : uint256 => readWord s.token "allowance" [msg.sender, msg.self]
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
}
#guard invalid.length == 8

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
end TestInferRemote
