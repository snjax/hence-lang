# A shared return path for balances and allowances

On [Token](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Token.lean), the `--compact-pairs` option reduced the executable code by 5 bytes. Deployment has become cheaper on 1 080 gas. Reading became more expensive on 20 gas over the entire series, the cost of changes in condition remained the same. One `totalSupply` call went up on the 12 gas, three `balanceOf` and five `allowance` on one gas each. Savings for deployment and 47 requests amounted to 1 060 gas on each of the two sets.

## Two series on the Anvil Cancun

[Original series](strict.tsv) includes seven zero translations. In [second](positive.tsv), their sums are replaced by one. All four images are assembled with 50 call prediction and equal method weights. The 0 and 20 names represent the expected percentage of zero transfers. Only the `--compact-pairs` flag changes in base and pairs.

| Image | Creation/execution, byte | Deployment | Initial calls | Reference amount | Calls in the second | Amount in second |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| base0 | 487 / 443 | 193 984 | 1 461 410 | 1 655 394 | 1 478 910 | 1 672 894 |
| pairs0 | 482 / 438 | 192 904 | 1 461 430 | 1 654 334 | 1 478 930 | 1 671 834 |
| base20 | 502 / 458 | 197 230 | 1 421 327 | 1 618 557 | 1 479 691 | 1 676 921 |
| pairs20 | 497 / 453 | 196 150 | 1 421 347 | 1 617 497 | 1 479 711 | 1 675 861 |

In [preceding run](../mixed/totals.tsv) among solc, Solar and Lithe the cheapest deployment was Solar v21. In this assembly, pairs0 saves 397 gas. By the sum of the original series pairs20 cheaper Solar v50 on 1 770 gas, in the second series pairs0 more expensive Solar v21 on 942. On non-deployment calls, the best Fixed option is more expensive than Solar v56 on 3 057 and 3 122 gases, respectively. For each series, a profile is selected after the fact. Competitors were not re-launched. The [comparison](../indexed/) uses weights from history and 100 call prediction. The price difference between that run and that also depends on the order of selectors.

## What the compiler has changed

* From the data generated on the stack, you can re-take the word length of 32 and calculate `32 << 156` instead of `1 << 161` to separate the storage keys, and you could save bytes in two writing methods.
* The read code for a pair of addresses computes the key and reaches the common `SLOAD` section and returns a single word. The rest of the reading methods pass the finished key through the transition. The builder compares options with different block locations, taking into account the cost of transitions, address size and deployment price. With a large number of reads, individual outputs may be more profitable.

## Reproduction and boundaries

From the root of the repository perform

```sh
python3 -B bench/toolchain.py
python3 -B bench/token_pairs.py --check
```

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/token_pairs.py) runs `certify` with `--trust native`, `--allow-constructor-suffix`, `--direct-entry`, `--mixed-jumps`, `--compact-debits`, `--fuse-widths`, `--compact-indexed` and table parameters. For each package, it runs `verify` without a profile and checks for matching results, logs, read results, bounces and behaviors at `STATICCALL`. Tests of the ABI, the constructor and the static call are carried out beyond the gas sum. The transaction price is taken from Anvil receipts.

The certificate refers to direct calls after successful creation. Key separation is verified for address pairs of 54 input requests of both series. For arbitrary pairs, the absence of collisions is not proven. The contract does not invoke other contracts and does not transfer control to the user. Gas prices were measured experimentally. [heshi](inputs.json) is tied to inputs, packages, and trust reports.
