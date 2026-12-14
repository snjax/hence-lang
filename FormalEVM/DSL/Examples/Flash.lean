import FormalEVM.DSL
import FormalEVM.DSL.Examples.Interfaces

namespace FormalEVM.DSL.Examples

def BorrowerABI : Interface := {
  functions := [⟨"onFlash", [.uint,.uint], .bool, .nonpayable⟩]
}

open scoped FormalEVM.DSL.Syntax

contract Flash {
  const lender = address(256)
  const asset = address(30)
  state fees: Nat
  event Settled(indexed address, Nat, Nat)
  error Underpaid(Nat, Nat)

  external view feesPaid() = fees

  external repay(amount: Nat) {
    let paid: Bool = call asset.transferFrom(msg.sender, lender, amount) using TokenABI certified Token
    require paid
    return true
  }

  external loan(borrower: address, amount: Nat) {
    require amount > 0
    let fee = 1 + amount / 1000
    let cash: Nat = call asset.balanceOf(lender) using TokenABI certified Token
    require amount <= cash
    let sent: Bool = call asset.transfer(borrower, amount) using TokenABI certified Token
    require sent
    let accepted: Bool = call borrower.onFlash(amount, fee) using BorrowerABI
      callback [repay] during flash
    require accepted
    let received: Nat = call asset.balanceOf(lender) using TokenABI certified Token
    require received >= cash + fee else Underpaid(received, cash + fee)
    fees += fee
    emit Settled(borrower, amount, fee)
    return fee
  }
}

contract Quote {
  external read(asset: address, owner: address) {
    let quantity: Nat = call asset.balanceOf(owner) using TokenABI assuming ExactBalance
    return quantity
  }
}

end FormalEVM.DSL.Examples
