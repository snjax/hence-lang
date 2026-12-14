import FormalEVM.DSL.Syntax
import FormalEVM.DSL.Examples.Interfaces

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

contract Token implements TokenABI {
  entity Account(owner: address) { balance: Nat }
  relation limit(Account, Account): Nat

  const supply = 10^24
  const unlimited = 2^256 - 1
  invariant sum(Account.balance) = supply

  constructor() {
    let creator = Account(msg.sender)
    require creator != zero else ERC20InvalidReceiver(creator)
    creator.balance = supply
    emit Transfer(zero, creator, supply)
  }

  external view name() = "Formal Token"
  external view symbol() = "FMT"
  external view decimals() = uint8(18)
  external view totalSupply() = supply
  external view balanceOf(account: Account) = account.balance
  external view allowance(owner: Account, spender: Account) = limit(owner, spender)

  transition move(src: Account, dst: Account, value: Nat) {
    require dst != zero else ERC20InvalidReceiver(dst)
    let available = src.balance
    require available >= value else ERC20InsufficientBalance(src, available, value)
    src.balance = ?
    dst.balance += value
    emit Transfer(src, dst, value)
  }

  external transfer(to: Account, value: Nat) {
    let src = Account(msg.sender)
    require src != zero else ERC20InvalidSender(src)
    move(src, to, value)
    return true
  }

  external approve(spender: Account, value: Nat) {
    let owner = Account(msg.sender)
    require owner != zero else ERC20InvalidApprover(owner)
    require spender != zero else ERC20InvalidSpender(spender)
    limit(owner, spender) = value
    emit Approval(owner, spender, value)
    return true
  }

  external transferFrom(owner: Account, to: Account, value: Nat) {
    let spender = Account(msg.sender)
    let allowed = limit(owner, spender)
    require allowed >= value else ERC20InsufficientAllowance(spender, allowed, value)
    require owner != zero else ERC20InvalidApprover(owner)
    require spender != zero else ERC20InvalidSpender(spender)
    if value != 0 {
      if allowed != unlimited { limit(owner, spender) -= value }
    }
    move(owner, to, value)
    return true
  }
}

end FormalEVM.DSL.Examples
