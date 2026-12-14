import FormalEVM.DSL.Syntax

namespace FormalEVM.DSL.Standard
open scoped FormalEVM.DSL.Syntax

interface TokenABI {
  view name(): string
  view symbol(): string
  view decimals(): uint8
  view totalSupply(): uint256
  view balanceOf(address): uint256
  view allowance(address, address): uint256

  transfer(address, uint256): bool
  approve(address, uint256): bool
  transferFrom(address, address, uint256): bool

  event Transfer(indexed address, indexed address, uint256)
  event Approval(indexed address, indexed address, uint256)

  error ERC20InvalidSender(address)
  error ERC20InvalidReceiver(address)
  error ERC20InvalidApprover(address)
  error ERC20InvalidSpender(address)
  error ERC20InsufficientAllowance(address, uint256, uint256)
  error ERC20InsufficientBalance(address, uint256, uint256)
}

end FormalEVM.DSL.Standard

/-- Keep the historical name for consumers of earlier certificate packages. -/
abbrev FormalEVM.DSL.Examples.TokenABI := FormalEVM.DSL.Standard.TokenABI
