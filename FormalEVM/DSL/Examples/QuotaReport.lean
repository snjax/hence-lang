import FormalEVM.DSL.Syntax

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

/- The migration uses the admin and version of an existing Quota V2.
   Its result is then projected to QuotaReport for all accounts at once. -/
contract QuotaRebase {
  state admin: address
  state version: Nat
  invariant version <= 3

  external rebase() {
    require msg.sender == admin
    require version == 2
    version = 3
  }
}

contract QuotaReport {
  entity Account(owner: address) { remaining: Nat spentMilli: Nat }
  state admin: address
  const scale = 1000
  invariant each a, a.remaining*scale + a.spentMilli <= 10^24*scale

  external consume(amount: Nat) {
    let user = Account(msg.sender)
    require amount <= user.remaining
    user.remaining -= amount
    user.spentMilli += amount*scale
  }

  external view available(who: Account) = who.remaining
  external view spentMilli(who: Account) = who.spentMilli
}

end FormalEVM.DSL.Examples
