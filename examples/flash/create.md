# Flash with three creations on Anvil addresses

In [FullFlash.hence](FullFlash.hence), you've got the lender, the borrower, and the startup settings. Three creation transactions in a row from the Anvil `0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266` sender with the initial nonce 0. Run from the root of the project.

```sh
python3 scripts/land_flash.py examples/flash/FullFlash.hence --out .work/FlashCreate --project .work/FlashProof
python3 scripts/land_flash.py examples/flash/FullFlash.hence --check .work/FlashCreate
python3 bench/flash_create.py examples/flash/FullFlash.hence --bundle .work/FlashCreate --boundaries
```

In `deploy Flash`, you can change the permission to write off `allowance`, the initial balances `pool` and `borrower`, and the sequence of the requested amounts `amounts`. The total replenishment is limited to the issue of the token. The parser accepts up to 128 applications and a file up to 4096 bytes. The specialization supports the specified addresses and logic of both contracts. For example, replacing the fee divider would require other proof of implementation. For the names of local variables and parentheses, the match of the resulting expression tree is important.

```text
callback flash.repay(amount: Nat) {
  require call asset.transferFrom(msg.sender, lender, amount)
  return true
}

require call borrower.onFlash(amount, fee) during flash
```

The only allowed reverse action of [during this phase](../../docs/flash-policy.md) is `repay` from the current borrower. He can pay the fee and fee with two calls. Reading `feesPaid`, the new `loan`, and attempting to call from another address when blocked are terminated without changing the state, returned data, or child calls. [WindowSpec](../../scripts/FlashWindow.lean.in) proves this for nested calls of any completed history in the execution model, including cancelled branches. For this property, the lender needs ABI external recipient. For the supplied `FlashClient`, it is further verified that a successful callback has the powers of a lender. The specific history of loans from this client is checked separately.

[Parser Lean](../../Hence/DSL/FlashSource.lean) reads bytes as data. The `delivered` theorem associates the same bytes with parameters, full declarations of both contracts, and reading protection. In the `.work/FlashCreate` directory, there will be `project.hence`, six hex files, `scenario.json` receipts and the `LandedFlash.lean` theorem. The optional `--project` retains a separate Lake design. `--check` mode checks each file against newly created trusted sources and runs Lean and `leanchecker`. The code from the presented folder is not executed. For the third team, you need an [local Anvil](../../bench/README.md).

Instead of a full project, you can still transfer [JSON](allowance.json) from [flash](README.md). There are eight files in this package, without `project.hence` and the obligation to parse declarations. The `python3 scripts/test_flash_source.py` command checks for full declaration, source swapping and all nine files, and matching bytes to the JSON script. For the JSON, a quick check is available without the Lean `python3 scripts/test_land_flash.py`. With the `--full` flag, she assembles a new project and verifies boundary cases and three knowingly incorrect statements about the address, loan status and gas of the creation.

| Nonce | Contract | Address | Initcode, byte | Runtime, byte | gas |
|---:|---|---|---:|---:|---:|
| 0 | Lender | `0x5fbdb2315678afecb367f032d93f642f64180aa3` | 566 | 548 | 171 819 |
| 1 | ERC‑20 | `0xe7f1725e7734ce288f8367e1bb143e90bb3f0512` | 806 | 709 | 231 713 |
| 2 | Borrower. | `0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0` | 318 | 194 | 123 455 |

The cost of creating a borrower is 103 531 at zero allowance. In other cases, it is equal to 123 431 plus 12 for each non-zero byte of the argument. There are two bytes in this example. Calls receive a budget of 34 500 for replenishment and 165 000 for a loan in excess of the transaction cost and data.

[Generator](../../scripts/land_flash.py) extends the address operands to PUSH20, transfers labels, and substitutes new positions into lemmas. DSL’s external contracts receive the same addresses. [Located](../../scripts/LandedFlash.lean.in) links the expanded code to [CREATE addresses](../../Hence/EVM/CreateAddress.lean) and one continuous history of operations. The `delivered` includes bytes of each constructor and runtime, addresses, creation gas, call inputs, and actual results of all applications. The proof is limited to this address configuration, valid transactions without an access list, free addresses of the contracts being created, and execution in the Cancun model of the project. Signature verification, ETH payment, and sender nonce change outside the model. The borrower calls `approve` in the constructor, this effect is verified by a separate permission specification.

[Verification of Anvil](../../bench/flash_create.py) verifies nonce, addresses, code, permission, logs, attached calls, failures, residues and paid gas creation. Bytecode and slots are not installed via RPC. The `--boundaries` flag adds eight control scenarios with the same three creations, including zero and perpetual allowance. Call gas is taken from Anvil receipts.
