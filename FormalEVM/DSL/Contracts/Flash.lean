import FormalEVM.DSL.CallbackSyntax
import FormalEVM.DSL
import FormalEVM.DSL.Examples.Interfaces

namespace FormalEVM.DSL.Examples

open scoped FormalEVM.DSL.Syntax FormalEVM.DSL.CallbackSyntax

interface BorrowerABI {
  onFlash(uint256, uint256): bool
}

phased contract Flash {
  endpoint Asset using TokenABI certified Token
  endpoint Borrower using BorrowerABI
  links distinct { lender: address asset: Asset }
  state fees: Nat
  event Settled(indexed address, Nat, Nat)
  error Underpaid(Nat, Nat)

  external view feesPaid() = fees

  callback flash.repay(amount: Nat) {
    require call asset.transferFrom(msg.sender, lender, amount)
    return true
  }

  external loan(borrower: Borrower, amount: Nat) {
    require amount > 0
    let fee = 1 + amount / 1000
    let cash: Nat = call asset.balanceOf(lender)
    require amount <= cash
    require call asset.transfer(borrower, amount)
    require call borrower.onFlash(amount, fee) during flash
    let received: Nat = call asset.balanceOf(lender)
    require received >= cash + fee else Underpaid(received, cash + fee)
    fees += fee
    emit Settled(borrower, amount, fee)
    return fee
  }
}

end FormalEVM.DSL.Examples
