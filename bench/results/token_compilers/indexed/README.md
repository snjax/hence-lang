# Shared return path for transfers and approvals

The `--compact-indexed` option reduced the Token execution code by 12 bytes in both profiles. On each 47 series, deployment and call together became cheaper by about 2 470 gas. The calls themselves went up on 124-134 gas.

## Results in Anvil Cancun

[First series](strict.tsv) has seven zero transfers. [second](positive.tsv) has them replaced by one. Receipt transaction costs for gas returns are listed. 0 and 20 represent the percentage of zero transfers.

| Assembly | Creation/execution, byte | Deployment | One, calls. | The first one. | Two, calls. | The second one. |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| fused0 | 499 / 455 | 196 582 | 1 458 864 | 1 655 446 | 1 476 366 | 1 672 948 |
| indexed0 | 487 / 443 | 193 984 | 1 458 990 | 1 652 974 | 1 476 490 | 1 670 474 |
| fused20 | 514 / 470 | 199 824 | 1 418 773 | 1 618 597 | 1 477 147 | 1 676 971 |
| indexed20 | 502 / 458 | 197 230 | 1 418 907 | 1 616 137 | 1 477 271 | 1 674 501 |

The [Solar](../mixed/totals.tsv) had the best sum in the first series, v50 (1 619 267), and the second v21 (1 670 892). If you choose a profile after measuring, Fixed is cheaper on 3 130 and 418 gases, respectively. With one fixed profile, the Fixed is inferior to the best of these competitors in one of the two series. On non-deployment calls, Solar v56 is ahead of the 617 and 682 gas. By deployment, Solar v21 is cheaper than indexed0 per 683 gas.

## Where the difference comes from

* The compiler compares the individual and common portions of `LOG3` and `true` returns, taking into account the cost of transitions and address lengths after layout. Event themes and data windows in memory each path defines independently. In these two builds, a common site added 15 gas to `approve` and 1 gas on a successful transfer.
* For the final allowance, the divisor is one, for the maximum it is zero. According to the rules EVM `DIV` with zero divisor gives zero. Lean tests this debit mask replacement for all word meanings. It saves 2 gases when checking the permit, including the subsequent revert. Zero translation on the short path in indexed20 misses the check.
* The `balanceOf` and `totalSupply` share a read and return area, 12 and 1 gas, respectively, and `allowance` has a separate return due to the use of memory to hash the key.

## Verification and reproduction

Only the `--compact-indexed` option is added to the [fused](../widths/README.md). The forecast is equal to 100 calls, the weights of `self1` are derived from the first series. `certify` with `--trust native` checks bytecode and the history of direct calls from successful creation. Key separation is proven for pairs derived from 54 queries of two series. For other couples, a separate justification is required. The `verify` restores the main package without a profile. The stand compares results, events, reverts and state. Separate ABI checks and static calls are not included in the price. Gas prices were measured experimentally.

For a complete check from the root of the project, perform

```sh
python3 -B bench/toolchain.py
python3 -B bench/token_mixed.py --check
python3 -B bench/token_debits.py --check
python3 -B bench/token_debits.py --fuse-widths --check
python3 -B bench/token_debits.py --compact-indexed --check
```

The last command repeats two new builds, checks the results against tables and [hashes](inputs.json). With `--write` instead of `--check`, it updates only this folder.
