# Flash with the constructor parameter

To locally check for full deployment, select [three creations at Anvil addresses](create.md). Below is the option with the dependency addresses.

[Script](allowance.json) specifies the borrower’s permission, two transfers from the issuer, and a list of orders in the base units of the token. Each `amounts` element initiates one application. Zero sums, lack of liquidity, permits or funds for fee give a revert with preservation of the state. The sum of the two replenishments must be included in the `10^24` release. All allowance values from zero to `2^256 − 1` inclusive are allowed. The maximum value gives unlimited approval. Transfers still change balances and leave this allowance intact.

```sh
lake build Hence.Flash.Allowance.Anvil
python3 scripts/allowance.py examples/flash/allowance.json --out .work/ExampleFlash
python3 scripts/allowance.py examples/flash/allowance.json --check .work/ExampleFlash
python3 scripts/test_allowance.py
```

The first two Python commands each time recalculate the receipts and check the `Hence.Flash.Allowance.delivered` theorem. `--out` creates a new folder. In `--check` mode, the contents of the specified folder are checked byte. The tests examine the zero and unlimited allowances separately and check for Lean failure on six modified statements.

| File. | Contents |
| --- | --- |
| `creation.hex` | 208 bytes with already added constructor argument |
| `runtime.hex` | 122 bytes of the verified borrower |
| `scenario.json` | Parameters, cost of creation and receipt of each application |
| `Certificate.lean` | Equality of execution and proof of [Checked](../../Hence/Flash/Allowance/Anvil.lean) |

In the example, the borrower gets 7 tokens and sets the allowance of 5 005. The 4 000 pool. The cost of creating the borrower is 107 211 gas under [price-theorem](../../Hence/Flash/Allowance/Cost.lean). The fee for a successful loan of `n` is `1 + n / 1000` with integer division.

| Application | The result | pool | Borrower. | Permission | Accumulated fee |
| ---: | --- | ---: | ---: | ---: | ---: |
| 0 | Revert | 4 000 | 7 | 5 005 | 0 |
| 4 001 | Revert | 4 000 | 7 | 5 005 | 0 |
| 3 000 | Issued | 4 004 | 3 | 2 001 | 4 |
| 1 999 | Issued | 4 006 | 1 | 0 | 6 |
| 1 998 | Revert | 4 006 | 1 | 0 | 6 |
| 1 | Revert | 4 006 | 1 | 0 | 6 |
| 2 | Revert | 4 006 | 1 | 0 | 6 |

[General theorem](../../Hence/Flash/Allowance/Replay.lean) is applicable to an arbitrary final list of ABI sums. [Receipt](../../Hence/Flash/Allowance/History.lean) connects deployment, replenishment, and the entire sequence of calls to bytes of three contracts. Enclosed calls are included in the lock check. Proof of a particular example checks each status and all four numbers in a row. Its computational cost increases with the length of the list.

In this profile, the lender's and token's addresses are given as 256 and 30. The [calculated for CREATE with nonce 2](../../Hence/Flash/GrantAddress.lean) borrower's address is the test sender. The entry conditions for the remaining contracts, the environment rules and the model's limitations are described in [Flash](../../Hence/Flash/README.md).

[Comparison with Anvil](../../bench/FlashAllowance.md) covers nine sets of parameters. In `--checked` mode, an Lean certificate is first built for each set.
