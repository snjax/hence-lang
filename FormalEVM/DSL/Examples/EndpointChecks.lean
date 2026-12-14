import FormalEVM.DSL
import FormalEVM.DSL.Examples.Interfaces

namespace FormalEVM.DSL.Examples.EndpointChecks
open scoped FormalEVM.DSL.Syntax

interface Read {
  view quote(address): uint256
  error Disabled(address)
}

interface Service extends Read {
  pure twice(uint256): uint256
  pay(address, uint256): bool
  ping()
  event Payment(indexed address, uint256)
}

example : Service = ⟨[
    ⟨"quote", [.address], .uint, .view⟩, ⟨"twice", [.uint], .uint, .pure⟩,
    ⟨"pay", [.address,.uint], .bool, .nonpayable⟩, ⟨"ping", [], .unit, .nonpayable⟩],
    [⟨"Payment",[.address,.uint],[true,false]⟩], [⟨"Disabled",[.address]⟩]⟩ := rfl

contract Bound {
  endpoint ServiceAt using Service certified Ledger
  state current: ServiceAt
  error Rejected(address)

  external submit(dest: ServiceAt, value: Nat) {
    let receiver = dest
    require call receiver.pay(msg.sender, value) else Rejected(dest)
    call current.ping()
  }
}

contract Explicit {
  state current: address
  error Rejected(address)

  external submit(dest: address, value: Nat) {
    let receiver = dest
    let ok: Bool = call receiver.pay(msg.sender, value) using Service certified Ledger
    require ok else Rejected(dest)
    call current.ping() using Service certified Ledger
  }
}

theorem same : Bound = {Explicit with name := "Bound"} := rfl

example : ((Bound.method "submit").bind
    (·.execute {args := [31,115],sender := 33} [.returned 0])).map (·.result) =
    some (.failure (.typed "Rejected" [31])) := by decide +kernel

/-- error: the endpoint already declares its interface and evidence -/
#guard_msgs in
contract Override {
  endpoint Asset using TokenABI certified Token
  external spend(asset: Asset) {
    require call asset.transfer(msg.sender, 1) using TokenABI
  }
}

/-- error: declare an endpoint or supply its ABI with using -/
#guard_msgs in
contract Unbound {
  external spend(asset: address) {
    require call asset.transfer(msg.sender, 1)
  }
}

/-- error: duplicate or reserved type -/
#guard_msgs in
contract Collision {
  endpoint Nat using TokenABI
}

end FormalEVM.DSL.Examples.EndpointChecks
