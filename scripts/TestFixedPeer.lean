import FormalEVM.DSL.Fixed.Contract
import FormalEVM.IR.Auto.InferRemote
import FormalEVM.IR.Auto.InferSends

open FormalEVM DSL.Fixed DSL.Fixed.Peer IR.Auto

namespace TestFixedPeer
interface Clearing {
  view quote(uint256, address) : uint256
  external settle(address, uint256) : bool
  external finalizeBatch() : bool
}

structure State where
  owner : Nat
  service : Nat

def slots (s : State) := [s.owner, s.service]

def methods : List (Endpoint State) := api (s, msg) {
  view estimate(n : uint256) : uint256 => readFrom s.service Clearing.quote(n, msg.sender)
  external run(n : uint256) => do
    requireTrue s.service Clearing.settle(msg.sender, n)
    requireTrue s.service Clearing.finalizeBatch()
    unchanged s
}

#guard (infer_interfaces methods using slots).map Header.canonical == ["quote(uint256,address)"]
#guard (infer_call_interfaces methods using slots).map Header.canonical ==
  ["settle(address,uint256)", "finalizeBatch()"]
#guard (infer_sends methods using slots).map SendPlan.args == [["sender","arg0"]]
#guard (infer_remotes methods using slots).map RemotePlan.args == [["arg0","sender"]]
#guard (infer_call_targets methods using slots at ⟨1,8⟩) == [8,8]
#guard (infer_targets methods using slots at ⟨1,8⟩) == [8]

-- Both sides denote Nat in the DSL. Forwarding must preserve the ABI type.
def wrongWrite : List (Endpoint State) := api (s, _msg) {
  external forward(n : uint256) => do
    requireTrue s.service Clearing.settle(n, n)
    unchanged s
}
def wrongRead : List (Endpoint State) := api (s, _msg) {
  view estimate(n : uint256) : uint256 => readFrom s.service Clearing.quote(n, n)
}
#guard_msgs (drop info) in
#check_failure (infer_sends wrongWrite using slots)
#guard_msgs (drop info) in
#check_failure (infer_remotes wrongRead using slots)
#guard_msgs (drop info) in
#check_failure (requireTrue 0 Clearing.settle(1))
#guard_msgs (drop info) in
#check_failure (readFrom 0 Clearing.quote(1, 2, 3))
#guard_msgs (drop info) in
#check_failure (requireTrue 0 Clearing.quote(1, 2))
#guard_msgs (drop info) in
#check_failure (readFrom 0 Clearing.settle(1, 2))
end TestFixedPeer

open DSL.Fixed.Concise in
contract ReadAndWrite (s, msg) {
  state service : address
  internal queryPrice(n) : Nat => do
    let value ← readFrom s.service TestFixedPeer.Clearing.quote(n, msg.sender)
    require (0 < value)
    let result ← checked (value + n)
    return result
  internal forward(n) : Nat => do
    require (0 < n)
    queryPrice(n)
  view price(n : uint256) : uint256 => forward(n)
  external pay(n : uint256) => do
    let value ← queryPrice(n)
    requireTrue s.service TestFixedPeer.Clearing.settle(msg.sender, value)
    unchanged s
}

def readWriteLayout (s : ReadAndWrite.State) := [s.service]
#guard (infer_remotes ReadAndWrite.methods using readWriteLayout).map (·.continuation) ==
  [some ⟨[.lt (.lit 0) (.arg 0)], [.lt (.lit 0) (.temp 0), .add (.temp 0) (.arg 0)], .temp 1⟩]
#guard (infer_call_interfaces ReadAndWrite.methods using readWriteLayout).map Header.canonical ==
  ["quote(uint256,address)", "settle(address,uint256)"]
#guard (infer_sends ReadAndWrite.methods using readWriteLayout).map (·.reads) == [[0]]
