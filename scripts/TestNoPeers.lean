import FormalEVM.IR.Auto.Batch.LocalSeries
import FormalEVM.DSL.Fixed.Peer
import FormalEVM.DSL.Fixed.Balances
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Token (s, msg) {
  state supply : Nat
  state balances : Nat[address]
  state limits : Nat[address, address]
  invariant sumsTo s.balances s.supply

  error Insufficient(address, uint256, uint256)
  event Transfer(indexed address, indexed address, uint256)
  event Approval(indexed address, indexed address, uint256)

  constructor(initial : uint256) =>
    return { supply := initial, balances := singleBalance msg.sender initial }

  view totalSupply() : uint256 => s.supply
  view balanceOf(owner : address) : uint256 => s.balances owner
  view allowance(owner : address, spender : address) : uint256 => s.limits owner spender

  external transfer(dst : address, n : uint256) : bool => do
    require (n ≤ s.balances msg.sender) else Insufficient(msg.sender, s.balances msg.sender, n)
    update s { balances[msg.sender] -= n, balances[dst] += n }
    emit Transfer(msg.sender, dst, n)

  external approve(spender : address, n : uint256) : bool =>
    update s { limits[msg.sender, spender] = n }
    emit Approval(msg.sender, spender, n)

  external transferFrom(owner : address, dst : address, n : uint256) : bool =>
    update s { balances[owner] -= n, balances[dst] += n, limits[owner, msg.sender] -= n unless max }
    emit Transfer(owner, dst, n)
}

open IR.Auto DSL.Fixed.Peer

-- A live sequence row defeats the test based on group kinds alone.
private def groups : List (Coverage.Group _root_.Token.State) :=
  [⟨[3], .sequence (fun _ => True)⟩]

#guard !Coverage.localRows groups
example : Coverage.NoPeers _root_.Token.methods groups := by
  verify_no_peers _root_.Token.methods

interface Asset {
  external transfer(address, uint256) : bool
}

-- A request after the same guard is still reachable.
contract Payout (s, msg) {
  state token : address
  state balances : Nat[address]
  error Insufficient(address, uint256, uint256)
  external pay(n : uint256) : bool => do
    require (n ≤ s.balances msg.sender) else Insufficient(msg.sender, s.balances msg.sender, n)
    requireTrue s.token Asset.transfer(msg.sender, n)
    update s { balances[msg.sender] -= n }
}

example : Dependencies (fun s r => r.target = s.token) Payout.methods := by
  verify_requests Payout.methods with [send]

#guard_msgs (drop info) in
#check_failure (show Coverage.NoPeers Payout.methods [⟨[0], .sequence (fun _ => True)⟩] from by
  verify_no_peers Payout.methods)

-- A read-only request also needs a peer.
contract Quote (s, _msg) {
  state token : address
  view held() : uint256 => readWord s.token "balanceOf" [_msg.self]
}

example : Dependencies (fun s r => r.target = s.token) Quote.methods := by
  verify_requests Quote.methods with [readWord]

#guard_msgs (drop info) in
#check_failure (show Coverage.NoPeers Quote.methods [⟨[0], .remote (fun _ => True)⟩] from by
  verify_no_peers Quote.methods)
