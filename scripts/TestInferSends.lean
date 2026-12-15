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
def headers := infer_call_interfaces methods using slots
def targets (s : State) := infer_call_targets methods using moved at s
#guard headers.map Header.canonical == ["transfer(address,uint256)",
  "transferFrom(address,address,uint256)", "transfer(address,uint256)",
  "transferFrom(address,address,uint256)"]
example (s : State) : targets s = [s.token,s.token,s.other,s.other] := rfl
#guard sends == [
  ⟨"pay", 0, 0xa9059cbb, ["sender","arg0"], ["uint256"], [], none, [], []⟩,
  ⟨"collect", 0, 0x23b872dd, ["sender","self","arg0"], ["uint256"], [(1,"arg0")], none, [], []⟩,
  ⟨"sweep", 3, 0xa9059cbb, ["sender","arg0"], ["uint256","uint256"], [(1,"arg1")], some 2, [], []⟩,
  ⟨"deposit", 3, 0x23b872dd, ["sender","self","arg1"], ["uint256","uint256"], [(1,"arg0")], some 2, [], []⟩]

def relocated := infer_sends methods.reverse using moved
#guard relocated.map (·.name) == ["deposit", "sweep", "collect", "pay"]
#guard relocated.map (·.target) == [2, 2, 1, 1]
#guard relocated.map (·.writes) == [[(3,"arg0")], [(3,"arg1")], [(3,"arg0")], []]
#guard relocated.map (·.caller) == [some 0, some 0, none, none]

-- Both owner and recipient may come directly from ABI address inputs.
def payments : List (Endpoint State) := api (s, msg) {
  external payTo(dst : address, n : uint256) => do
    transfer s.token dst n
    unchanged s
  external forward(dst : address, n : uint256, owner : address) => do
    require (msg.sender = s.manager)
    transferFrom s.other owner dst n
    update s { last = n }
  external receiveFor(n : uint256, owner : address) => do
    transferFrom s.token owner msg.self n
    update s { last = owner }
}
def typed := infer_sends payments using slots
#guard typed == [
  ⟨"payTo", 0, 0xa9059cbb, ["arg0","arg1"], ["address","uint256"], [], none, [], []⟩,
  ⟨"forward", 3, 0x23b872dd, ["arg2","arg0","arg1"], ["address","uint256","address"],
    [(1,"arg1")], some 2, [], []⟩,
  ⟨"receiveFor", 0, 0x23b872dd, ["arg1","self","arg0"], ["uint256","address"],
    [(1,"arg1")], none, [], []⟩]

def payTo (dst : Nat) := payments[0].admit ⟨4, 7, 42, 71⟩ ⟨10, 11, 0⟩ [dst, 2^256 - 1]
#guard (match payTo (2^160 - 1) with
  | .call req resume =>
    req.args == [2^160 - 1, 2^256 - 1] &&
      match resume (.returned [1]) with
      | .done r => slots r.state == [42, 7, 4, 71] && r.logs.isEmpty && r.values.isEmpty
      | _ => false
  | _ => false)
#guard (match payTo (2^160) with | .fail => true | _ => false)

-- A pure record computed before sending does not perform an early write.
def staged : List (Endpoint State) := api (s, msg) {
  external record(n : uint256) => do
    let result ← (update s { last = n } : Flow (Result State))
    transfer s.other msg.sender n
    return result
}
#guard (infer_sends staged using slots) ==
  [⟨"record", 3, 0xa9059cbb, ["sender","arg0"], ["uint256"], [(1,"arg0")], none, [], []⟩]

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

def two : List (Endpoint State) := api (s, msg) {
  external twice(n : uint256) => do
    transfer s.token msg.sender n
    transfer s.other msg.sender n
    return {state := s}
}
#guard (infer_sends two using slots) == [
  ⟨"twice", 0, 0xa9059cbb, ["sender","arg0"], ["uint256"], [], none,
    [⟨3, 0xa9059cbb, ["sender","arg0"], []⟩], []⟩]
example (s : State) : (infer_call_targets two using slots at s) = [s.token, s.other] := rfl
#guard (infer_call_interfaces two using slots).map Header.name == ["transfer", "transfer"]

-- Write all changed slots in storage order. Even a result prepared before
-- the calls becomes observable only on the final successful continuation.
def publish : List (Endpoint State) := api (s, msg) {
  external twoWrites(n : uint256) => do
    transfer s.token msg.sender n
    update s { last = n, other = n }
  external rotate(dst : address, n : uint256, asset : address) => do
    let result ← (update s { manager = dst, token = asset, last = n } : Flow (Result State))
    transfer s.token dst n
    transfer s.other dst n
    return result
}
#guard (infer_sends publish using slots).map (·.writes) ==
  [[(1,"arg0"),(3,"arg0")], [(0,"arg2"),(1,"arg1"),(2,"arg0")]]
#guard (infer_sends publish using moved).map (·.writes) ==
  [[(2,"arg0"),(3,"arg0")], [(0,"arg0"),(1,"arg2"),(3,"arg1")]]

def rotate := publish[1].admit ⟨4, 7, 42, 71⟩ ⟨10, 11, 0⟩ [8, 9, 12]
#guard (match rotate with
  | .call req k =>
    req.target == 42 && (match k (.returned [0]) with | .fail => true | _ => false) &&
      match k (.returned [1]) with
      | .call next completeCall =>
        next.target == 71 && (match completeCall .reverted with | .fail => true | _ => false) &&
          match completeCall (.returned [1]) with
          | .done r => slots r.state == [12, 9, 8, 71]
          | _ => false
      | _ => false
  | _ => false)

def calculated : List (Endpoint State) := api (s, msg) {
  external half(n : uint256) => do
    require (0 < n)
    let a ← DSL.Checked.div n 2
    transfer s.token msg.sender a
    update s { last += a }
}
#guard (infer_sends calculated using slots).map (·.args) == [["sender","temp0"]]

def invalid : List (Endpoint State) := api (s, msg) {
  external lateWrong(n : uint256) => do
    transfer s.token msg.sender n
    transfer s.other n n
    unchanged s
  external untypedAddress(n : uint256) => do
    transfer s.token n n
    return {state := s}
  external transformed(n : uint256) => do
    transfer s.token msg.sender n
    update s { last = n + 1 }
  external invalidLaterWrite(n : uint256) => do
    transfer s.token msg.sender n
    update s { last = n, other = n + 1 }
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
  external unsupportedGuard(n : uint256) => do
    transfer s.token msg.sender n
    require (msg.sender ≠ s.manager)
    return {state := s}
  external wrongType(n : address) => do
    transfer s.token msg.sender n
    return {state := s}
  external unexpectedResult(n : uint256) => do
    transfer s.token msg.sender n
    return {state := s, values := [n]}
  external swapped(dst : address, n : uint256) => do
    transfer s.token n dst
    unchanged s
  external badOwner(owner : uint256, dst : address, n : uint256) => do
    transferFrom s.token owner dst n
    unchanged s
  external badDst(owner : address, dst : uint256, n : uint256) => do
    transferFrom s.token owner dst n
    unchanged s
  external badAmount(owner : address, n : address) => do
    transferFrom s.token owner msg.self n
    unchanged s
  external forged(n : uint256) => do
    let dst ← DSL.Checked.add n 1
    transfer s.token dst n
    unchanged s
  external unsupported(_flag : bool, n : uint256) => do
    transfer s.token msg.sender n
    unchanged s
}
#guard invalid.length == 16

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
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 10).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 11).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 12).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 13).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 14).take 1) using slots)

#guard_msgs (drop info) in
#check_failure (infer_sends ((invalid.drop 15).take 1) using slots)

-- A read reply is an ordered symbol. It is distinct from both action
-- arguments and any later reply even for two identical requests.
def measured : List (Endpoint State) := api (s, msg) {
  external sweepAll() => do
    let n ← readWord s.token "balanceOf" [msg.self]
    transfer s.token msg.sender n
    let m ← readWord s.token "balanceOf" [msg.self]
    update s { last = m }
}
#guard (infer_remotes measured using slots).isEmpty
#guard (infer_sends measured using slots).map (·.reads) == [[0, 2]]
#guard (infer_sends measured using slots).map (·.writes) == [[(1,"temp1")]]
#guard (infer_sends measured using slots).map (·.following.map (·.args)) == [[["sender","temp0"],["self"]]]
#guard (infer_call_interfaces measured using slots).map Header.view == [true,false,true]

-- Interleaved checks see only the results available at their location.
def differential : List (Endpoint State) := api (s, msg) {
  external exchange(n : uint256, limit : uint256) => do
    let x ← readWord s.token "balanceOf" [msg.self]
    transferFrom s.token msg.sender msg.self n
    let y ← readWord s.token "balanceOf" [msg.self]
    let delta ← DSL.Checked.sub y x
    require (limit ≤ delta)
    transfer s.other msg.sender delta
    update s { last += delta }
}
def exchange := infer_sends differential using slots
#guard exchange.map (·.reads) == [[0,2]]
#guard exchange.map (·.following.map (·.before)) ==
  [[[], [], [.sub (.temp 1) (.temp 0), .le (.arg 1) (.temp 2)]]]
#guard exchange.map (·.following.map (·.args)) ==
  [[["sender","self","arg0"], ["self"], ["sender","temp2"]]]
#guard (infer_send_updates differential using slots).map (·.2.tests) ==
  [[.add (.slot 1) (.temp 2)]]

end TestInferSends
