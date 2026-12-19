# General verification of two addresses in ABI

The `--fuse-widths` option reduces the Token execution code by ten bytes and saves 365 gas in each of the two 47 series. In `allowance` and `transferFrom`, the compiler combines two words through `OR` before shifting to 160 bits. Lean checks bytes that the result is zero after the shift if and only if both source words represent addresses.

At the correct addresses, one check costs 34 gas instead of 50 and takes 13 bytes instead of 18. With dirty older bits of the first word, a failure is 9 times more expensive because the compiler reads both words before the transition. The remaining gas for successful execution depends on the selected bytecode. Checks of call type, data sizes and static call result are saved.

## The cost is Anvil Cancun

[first-line](strict.tsv) has seven zero translations. In [second](positive.tsv), the sum of each of these transfers is equal to one. The numbers 0 and 20 represent the forecast of the percentage of zero transfers. The table shows the cost of transactions on receipts, taking into account gas returns. For 22 calls, the savings were 16 gas, for `transferFrom.allEqual` after the return it was 13.

| Assembly | Creation/execution, byte | Deployment | One, calls. | The first one. | Two, calls. | The second one. |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| compact0 | 509 / 465 | 198 742 | 1 459 229 | 1 657 971 | 1 476 731 | 1 675 473 |
| fused0 | 499 / 455 | 196 582 | 1 458 864 | 1 655 446 | 1 476 366 | 1 672 948 |
| compact20 | 524 / 480 | 201 972 | 1 419 138 | 1 621 110 | 1 477 512 | 1 679 484 |
| fused20 | 514 / 470 | 199 824 | 1 418 773 | 1 618 597 | 1 477 147 | 1 676 971 |

If you choose the best sums separately for each series after measurements, Fixed is cheaper than [Solar v50](../mixed/totals.tsv) by 670 gas in the first and more expensive Solar v21 by 2 056 in the second. For the cost of one Solar v56 calls ahead of the 483 and 558 gas, respectively. The winnings depend on the composition of the requests.

## Reproduction

To the [compact](../debits/README.md) with 100 call prediction and `self1` weights, only the `--fuse-widths` option is added. The stand checks behavior on direct calls, including events, state, failures and early exit from a static call. Individual ABI samples and static calls are not included in the sum. `certify` uses `--trust native` and verifies key sharing for the pair area derived from 54 requests of the two series. Arbitrary couples remain outside this guarantee. `verify` independently restores the main package bytes without a profile. The gas was measured experimentally.

From the root of the repository perform

```sh
python3 -B bench/toolchain.py
python3 -B bench/token_mixed.py --check
python3 -B bench/token_debits.py --check
python3 -B bench/token_debits.py --fuse-widths --check
```

The last command takes the published initial measurements, repeats both new builds, and compares the results to [hashes](inputs.json). The `--write` option instead of `--check`, this command updates only this folder.
