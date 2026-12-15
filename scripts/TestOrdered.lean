import FormalEVM.IR.Auto.Batch.Ordered
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer IR.Auto.Batch.Timed IR.Auto.Coverage

namespace TestOrdered

interface Coin {
  external transferFrom(address, address, uint256) : bool
  external transfer(address, uint256) : bool
  view balanceOf(address) : uint256
}

contract Pool (s, _msg) {
  state token : address
  state last : Nat
  view recent() : uint256 => s.last
  view balance() : uint256 => readFrom s.token Coin.balanceOf(_msg.self)
  external deposit(amount : uint256) => do
    requireTrue s.token Coin.transferFrom(_msg.sender, _msg.self, amount)
    update s {last = amount}
  external pay(user : address, amount : uint256) => do
    insist (0 < amount) "zero"
    if amount > s.last then .fail
    else
      requireTrue s.token Coin.transfer(user, amount)
      requireTrue s.token Coin.transfer(_msg.sender, amount)
      update s {last -= amount}
  external reset() => do
    update s {last = 0}
}

def layout : List (Group Pool.State) :=
  [⟨[0], .getter []⟩, ⟨[1], .remote (fun _ => True)⟩, ⟨[2,3], .sequence (fun _ => True)⟩,
   ⟨[4], .write⟩]

example : ∀ d ∈ Pool.methods, Classified Pool.methods layout d := by
  verify_token_actions Pool.methods

-- Include every selected source endpoint, even if the prover gets a bad partition.
def wrong : List (Group Pool.State) :=
  [⟨[0,1,2,4], .write⟩, ⟨[3], .sequence (fun _ => True)⟩]

#guard_msgs (drop info) in
#check_failure (show ∀ d ∈ Pool.methods, Classified Pool.methods wrong d from by
  verify_token_actions Pool.methods)

example : Sends.predicted (Pool.methods[3].admit ⟨7,20⟩ ⟨3,5,0⟩ [9,4]) =
    [PostExpr.payment 7 9 4, PostExpr.payment 7 3 4] := by decide +kernel

def unsafeMethods : List (Endpoint Nat) :=
  [action "ignore" [] (fun s _ =>
    .call (PostExpr.payment 7 3 4) (fun _ => .done ⟨s,[],[]⟩))]
def route : List (Group Nat) := [⟨[0], .sequence (fun _ => True)⟩]

#guard_msgs (drop info) in
#check_failure (show ∀ d ∈ unsafeMethods, Classified unsafeMethods route d from by
  verify_token_actions unsafeMethods)

example : (unsafeMethods[0].admit 0 ⟨3,5,0⟩ []).replay
    [(PostExpr.payment 7 3 4,.returned [0])] = some (.success ⟨0,[],[]⟩) := rfl

#print axioms Certified.allTokenEffects
end TestOrdered
