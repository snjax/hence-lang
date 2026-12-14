import FormalEVM.DSL.Syntax

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

contract Quota {
  entity Account(owner: address) { limit: Nat used: Nat }
  state admin: address
  state version: Nat
  const cap = 10^24

  invariant each a, a.limit <= cap
  invariant each a, a.used <= a.limit
  invariant version >= 1
  invariant version <= 2

  constructor() {
    admin = msg.sender
    version = 1
  }

  external setLimit(who: Account, amount: Nat) {
    require msg.sender == admin
    require version == 1
    require amount <= cap
    who.limit = amount
  }

  external upgrade() {
    require msg.sender == admin
    require version == 1
    version = 2
  }

  external consume(amount: Nat) {
    require version == 2
    let user = Account(msg.sender)
    require user.used + amount <= user.limit
    user.used += amount
  }

  external view available(who: Account) = who.limit - who.used
}

end FormalEVM.DSL.Examples
