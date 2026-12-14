import FormalEVM.DSL.Core

namespace FormalEVM.DSL.Examples

def TokenABI : Interface := {
  functions := [
    ⟨"name", [], .string, .view⟩,
    ⟨"symbol", [], .string, .view⟩,
    ⟨"decimals", [], .uint8, .view⟩,
    ⟨"totalSupply", [], .uint, .view⟩,
    ⟨"balanceOf", [.address], .uint, .view⟩,
    ⟨"allowance", [.address, .address], .uint, .view⟩,
    ⟨"transfer", [.address, .uint], .bool, .nonpayable⟩,
    ⟨"approve", [.address, .uint], .bool, .nonpayable⟩,
    ⟨"transferFrom", [.address, .address, .uint], .bool, .nonpayable⟩]
  events := [
    ⟨"Transfer", [.address, .address, .uint], [true, true, false]⟩,
    ⟨"Approval", [.address, .address, .uint], [true, true, false]⟩]
  errors := [
    ⟨"ERC20InvalidSender", [.address]⟩,
    ⟨"ERC20InvalidReceiver", [.address]⟩,
    ⟨"ERC20InvalidApprover", [.address]⟩,
    ⟨"ERC20InvalidSpender", [.address]⟩,
    ⟨"ERC20InsufficientAllowance", [.address, .uint, .uint]⟩,
    ⟨"ERC20InsufficientBalance", [.address, .uint, .uint]⟩]
}

end FormalEVM.DSL.Examples
