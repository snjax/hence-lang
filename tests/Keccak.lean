import FormalEVM.EVM.Keccak

/- Concrete vectors cross-checked against web3_sha3 on Anvil. The proofs
   here reduce the complete function in Lean's kernel with no RPC calls. -/
namespace FormalEVM.EVM.Keccak.Tests

theorem add_digest : keccak "add(uint256,uint256)".toUTF8.toList =
    0x771602f7f25ce61b0d4f2430f7e4789bfd9e6e4029613fda01b7f2c89fbf44ad := by
  decide +kernel

theorem add_selector : methodID "add(uint256,uint256)" = 0x771602f7 := by
  unfold methodID
  rw [add_digest]
  decide +kernel

example : keccak [] =
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 := by decide +kernel
example : keccak "abc".toUTF8.toList =
    0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45 := by decide +kernel

private def sequence (n : Nat) : Bytes := (List.range n).map UInt8.ofNat

example : keccak (sequence 135) =
    0xcbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62 := by decide +kernel
example : keccak (sequence 136) =
    0x7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e := by decide +kernel
example : keccak (sequence 137) =
    0xac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db := by decide +kernel
example : keccak (List.replicate 272 0) =
    0xa8005c7a3125b6c3629b4181eca54d18721e41fef639718d205beb00b366ed7d := by decide +kernel

example : methodID "name()" = 0x06fdde03 := by decide +kernel
example : methodID "symbol()" = 0x95d89b41 := by decide +kernel
example : methodID "decimals()" = 0x313ce567 := by decide +kernel
example : methodID "totalSupply()" = 0x18160ddd := by decide +kernel
example : methodID "balanceOf(address)" = 0x70a08231 := by decide +kernel
example : methodID "allowance(address,address)" = 0xdd62ed3e := by decide +kernel
example : methodID "transfer(address,uint256)" = 0xa9059cbb := by decide +kernel
example : methodID "approve(address,uint256)" = 0x095ea7b3 := by decide +kernel
example : methodID "transferFrom(address,address,uint256)" = 0x23b872dd := by decide +kernel

example : methodID "ERC20InvalidApprover(address)" = 0xe602df05 := by decide +kernel
example : methodID "ERC20InvalidSpender(address)" = 0x94280d62 := by decide +kernel
example : methodID "ERC20InvalidSender(address)" = 0x96c6fd1e := by decide +kernel
example : methodID "ERC20InvalidReceiver(address)" = 0xec442f05 := by decide +kernel
example : methodID "ERC20InsufficientAllowance(address,uint256,uint256)" = 0xfb8f41b2 := by decide +kernel
example : methodID "ERC20InsufficientBalance(address,uint256,uint256)" = 0xe450d38c := by decide +kernel

example : keccak "Transfer(address,address,uint256)".toUTF8.toList =
    0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef := by decide +kernel
example : keccak "Approval(address,address,uint256)".toUTF8.toList =
    0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925 := by decide +kernel

#print axioms add_digest
#print axioms add_selector
end FormalEVM.EVM.Keccak.Tests
