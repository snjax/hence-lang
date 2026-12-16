import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.DSL.Fixed.CheckedMath
import FormalEVM.IR.Auto.InferRemote
import FormalEVM.IR.Auto.Interfaces

open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed DSL.Fixed.Peer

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
  ⟨"live", 1, 0x70a08231, ["self"], none, [], none, []⟩,
  ⟨"sync", 3, EVM.methodID "price()", [], some 0, [], none, []⟩,
  ⟨"mine", 1, 0x70a08231, ["sender"], none, [], none, []⟩,
  ⟨"pull", 3, EVM.methodID "score(address)", ["sender"], some 2, [], none, []⟩]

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
  ⟨"first", 1, 0xdd62ed3e, ["sender", "self"], none, [], none, []⟩,
  ⟨"second", 1, 0xdd62ed3e, ["self", "sender"], some 2, [], none, []⟩]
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

-- One storage reserve and one external reserve. The price checks must stay
-- after the call even if they refer only to local operands.
def quotes : List (Endpoint State) := api (s, msg) {
  view quoteIn(n : uint256) : uint256 => do
    require (0 < n)
    let y ← readWord s.token "balanceOf" [msg.self]
    require (0 < s.amount ∧ 0 < y)
    let net ← checked (n * 997)
    let price ← checked (net * y / (s.amount * 1000 + net))
    return price
  view quoteOut(n : uint256) : uint256 => do
    require (0 < n)
    let y ← readWord s.token "balanceOf" [msg.self]
    require (0 < s.amount ∧ n < y)
    let price ← checked (s.amount * n * 1000 / ((y - n) * 997) + 1)
    return price
}

def pricing := infer_remotes quotes using slots
#eval RemotePlan.exportPlans pricing
#guard pricing.map (·.continuation) == [
  some ⟨[.lt (.lit 0) (.arg 0)],
    [.lt (.lit 0) (.slot 0), .lt (.lit 0) (.temp 0),
     .mul (.arg 0) (.lit 997), .mul (.temp 1) (.temp 0), .mul (.slot 0) (.lit 1000),
     .add (.temp 3) (.temp 1), .div (.temp 2) (.temp 4)], .temp 5⟩,
  some ⟨[.lt (.lit 0) (.arg 0)],
    [.lt (.lit 0) (.slot 0), .lt (.arg 0) (.temp 0),
     .mul (.slot 0) (.arg 0), .mul (.temp 1) (.lit 1000), .sub (.temp 0) (.arg 0),
     .mul (.temp 3) (.lit 997), .div (.temp 2) (.temp 4), .add (.temp 5) (.lit 1)], .temp 6⟩]
#guard (infer_targets quotes using moved at ⟨13,7,19,0⟩) == [13,13]
#guard (infer_interfaces quotes using moved).map Header.canonical ==
  ["balanceOf(address)", "balanceOf(address)"]
#guard ((RemotePlan.json remotes[0]).getObjVal? "before").isOk == false
#guard ((RemotePlan.json pricing[0]).getObjVal? "result").toOption ==
  some (Update.Source.temp 5).json

-- A terminal read can follow guards with no continuation. Conversely a
-- discarded arithmetic result still has to fit, even when returning the reply.
def guarded : List (Endpoint State) := api (s, msg) {
  view gated(a : address) : uint256 => do
    require (a = msg.sender)
    readWord s.token "balanceOf" [a]
  view bounded(n : uint256) : uint256 => do
    let y ← readWord s.oracle "price" []
    let _fit ← checked (n * y)
    return y
}
#guard (infer_remotes guarded using moved).map (·.continuation) == [
  some ⟨[.eq (.arg 0) .caller], [], .temp 0⟩,
  some ⟨[], [.mul (.arg 0) (.temp 0)], .temp 0⟩]

interface Rates {
  view quote(uint256, address) : uint256
  view pair(uint256, uint256) : uint256
}

-- A reply, calculation, two more replies and a final calculation all
-- share one temporary namespace. Guards do not advance it.
def chain : List (Endpoint State) := api (s, msg) {
  view estimate(owner : address, n : uint256) : uint256 => do
    require (0 < n)
    let x ← readWord s.token "balanceOf" [msg.self]
    let d ← checked (x + n)
    require (d ≤ s.cached)
    let y ← readFrom s.oracle Rates.quote(d, owner)
    let z ← readFrom s.oracle Rates.pair(y, x)
    require (0 < z)
    let result ← checked (z - d)
    return result
  view localValue() : uint256 => s.amount
  view repeated() : uint256 => do
    let y ← readWord s.token "balanceOf" [msg.self]
    require (0 < y)
    readWord s.oracle "price" []
  view forwardedReply() : uint256 => do
    let y ← readWord s.oracle "price" []
    readFrom s.token Rates.quote(y, msg.sender)
}

def chains := infer_remotes chain using slots
#guard chains.map (·.name) == ["estimate","repeated","forwardedReply"]
#guard chains.map (·.following) == [
  [⟨3, EVM.methodID "quote(uint256,address)", ["temp1","arg0"],
     [.add (.temp 0) (.arg 1), .le (.temp 1) (.slot 2)]⟩,
   ⟨3, EVM.methodID "pair(uint256,uint256)", ["temp2","temp0"], []⟩],
  [⟨3, EVM.methodID "price()", [], [.lt (.lit 0) (.temp 0)]⟩],
  [⟨1, EVM.methodID "quote(uint256,address)", ["temp0","sender"], []⟩]]
#guard chains.map (·.continuation) == [
  some ⟨[.lt (.lit 0) (.arg 1)], [.lt (.lit 0) (.temp 3), .sub (.temp 3) (.temp 1)], .temp 4⟩,
  some ⟨[], [], .temp 1⟩, some ⟨[], [], .temp 1⟩]
#guard ((RemotePlan.json pricing[0]).getObjVal? "following").isOk == false
#guard ((RemotePlan.json chains[2]).getObjVal? "following").toOption ==
  some (Lean.Json.arr #[Lean.Json.mkObj [
    ("target", Lean.toJson 1), ("tag", Lean.toJson (EVM.methodID "quote(uint256,address)")),
    ("args", Lean.toJson ["temp0","sender"]), ("before", .arr #[])]])
def chainGroups := infer_read_groups chain using moved
#guard chainGroups.map (·.map Header.canonical) == [
  ["balanceOf(address)", "quote(uint256,address)", "pair(uint256,uint256)"],
  ["balanceOf(address)", "price()"], ["price()", "quote(uint256,address)"]]
def chainHeaders := infer_interfaces chain using slots
def chainTargets (s : State) := infer_targets chain using moved at s
#guard chainHeaders.map Header.canonical == chainGroups.flatten.map Header.canonical
#guard chainTargets ⟨13,7,19,0⟩ == [13,19,19,13,19,19,13]
#guard (infer_remotes chain using moved).map (·.following.map (·.target)) == [[0,0], [0], [2]]

example : FixedPeers chainTargets chain ∧ Interfaces chainHeaders chain := by
  verify_interfaces chain with chainTargets and chainHeaders [readWord] [readWord]

-- Checked arithmetic may precede a view's first request, including one
-- returned directly. It shares temporary indices with replies and later math.
def computed : List (Endpoint State) := api (s, msg) {
  view early(n : uint256) : uint256 => do
    let x ← checked (n * 2)
    let y ← readWord s.token "balanceOf" [msg.self]
    let z ← checked (x + y)
    return z
  view direct(n : uint256) : uint256 => do
    let net ← checked (n * 997 / 1000)
    require (0 < net)
    readFrom s.oracle Rates.quote(net, msg.sender)
  view combined(n : uint256) : uint256 => do
    let x ← checked (n + s.amount)
    let y ← readFrom s.oracle Rates.quote(x, msg.self)
    let z ← checked (x + y)
    readFrom s.token Rates.pair(z, y)
}

def computedPlans := infer_remotes computed using slots
#guard computedPlans.map (·.args) == [["self"], ["temp1","sender"], ["temp0","self"]]
#guard computedPlans.map (·.continuation) == [
  some ⟨[.mul (.arg 0) (.lit 2)], [.add (.temp 0) (.temp 1)], .temp 2⟩,
  some ⟨[.mul (.arg 0) (.lit 997), .div (.temp 0) (.lit 1000), .lt (.lit 0) (.temp 1)],
        [], .temp 2⟩,
  some ⟨[.add (.arg 0) (.slot 0)], [], .temp 3⟩]
#guard computedPlans.map (·.following) == [[], [],
  [⟨1, EVM.methodID "pair(uint256,uint256)", ["temp2","temp1"], [.add (.temp 0) (.temp 1)]⟩]]
#guard ((RemotePlan.json computedPlans[1]).getObjVal? "following").isOk == false

def computedWrite : List (Endpoint State) := api (s, msg) {
  external sync(n : uint256) => do
    let x ← checked (n * 2)
    let y ← readFrom s.oracle Rates.quote(x, msg.self)
    update s { cached = y }
}
#guard_msgs (drop info) in
#check_failure (infer_remotes computedWrite using slots)

def unsupportedViews : List (Endpoint State) := api (s, msg) {
  view unchecked(n : uint256) : uint256 => do
    let y ← readWord s.token "balanceOf" [msg.self]
    return y + n
  view computedAddress(n : uint256) : uint256 => do
    let x ← checked (n * 2)
    readWord s.token "balanceOf" [x]
  view uncheckedAddress() : uint256 => do
    let y ← readWord s.oracle "price" []
    readWord s.token "balanceOf" [y]
  view dynamicPeer() : uint256 => do
    let y ← readWord s.oracle "price" []
    readWord y "balanceOf" [msg.sender]
}
#guard_msgs (drop info) in
#check_failure (infer_remotes (unsupportedViews.take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((unsupportedViews.drop 1).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes ((unsupportedViews.drop 2).take 1) using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes (unsupportedViews.drop 3) using slots)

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
