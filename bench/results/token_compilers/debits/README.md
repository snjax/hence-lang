# Checking balances before debits in Token

The `--compact-debits` flag saves eight bytes of execution code and 335 to 434 gas per 47 calls compared to the same [mixed](../mixed/README.md) profile. None of the measured calls have gone up. The flag is explicitly included.

The compiler checks remainder and allowance to `SUB` on local translations with indexed event. When there is a shortage of funds, the transition immediately leads to rejection. When calculating the allowance key, two values are already on the stack to record the event. The compiler reuses them instead of two more `PUSH1`s. Lean checks the actual sequence of operations, including comparison, both branching outcomes, and subtraction only on the successful branch.

## The cost is Anvil Cancun

[first-line](strict.tsv) has seven zero-sum transfers. In [second](positive.tsv), the sum of each is equal to one. The numbers 0 and 20 in the names set the forecast of the percentage of zero transfers. Compare lines with the same forecast within the same series. The table shows prices from receipts, including the base transaction cost and gas returns.

| Assembly | Creation/execution, byte | Deployment | One, calls. | The first one. | Two, calls. | The second one. |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| mixed0 | 517 / 473 | 200 472 | 1 459 663 | 1 660 135 | 1 477 135 | 1 677 607 |
| compact0 | 509 / 465 | 198 742 | 1 459 229 | 1 657 971 | 1 476 731 | 1 675 473 |
| mixed20 | 532 / 488 | 203 718 | 1 419 473 | 1 623 191 | 1 477 916 | 1 681 634 |
| compact20 | 524 / 480 | 201 972 | 1 419 138 | 1 621 110 | 1 477 512 | 1 679 484 |

Successful non-zero `transfer` cheaper by 9 gas, `transferFrom` by 14-18. Failure saves 12 or 21 gas. The 20% forecast variant handles zero translation without reading or writing persistent storage. The price of this journey has remained the same. The cost of reading requests and `approve` also matched.

If you take the best amount for each series after the measurements, the Fixed saves 2 081 and 2 134 gas compared to mixed. It is inferior to [best Solar builds](../mixed/totals.tsv) on 1 843 and 4 581 gas. When counting some calls, the advantage of Solar v56 is 848 and 923 gas. These results relate to specific histories and profiles.

## Verification and reproduction

Both new builds use `--trust native --direct-entry --mixed-jumps`, `--allow-constructor-suffix --expected-calls 100` and [self1](../sweep/README.md) weights on the same 47 calls. First, `certify` checks the code and key division of the table for the 54 query pair area of both series. The independent `verify` checks the main package without a profile. Separation of keys for arbitrary address pairs remains outside of this verification. [Hashes of checks](inputs.json) relates the results to the original series.

The booth compares state, events, returns, bounces and early exclusion in `STATICCALL` for changing techniques with correct arguments, including insufficient balance. Here, direct calls of a local token are measured. ABI checks, constructor and static calls are not included in the price. The gas cost was measured experimentally.

To reproduce from the root of the repository, perform

```sh
python3 -B bench/toolchain.py
python3 -B bench/token_mixed.py --check
python3 -B bench/token_debits.py --check
```

The second command reassembles and verifies the original Fixed, Solar, Lithe, and solc variants. [Three.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/token_debits.py) takes their published results, re-certifies both new Fixed builds, and repeats the measurements. The last command's `--write` option only updates this folder.
