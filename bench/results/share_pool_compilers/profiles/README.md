# Profile impact on SharePool cost

When 100 calls were predicted, equal weights and frequency weights gave the same bytecode. Deployment and 57 requests cost **2 806 575**. That’s less by the 15 660 than the best build of the Solar at the overall price. In 100 000’s forecast, the cost of the same calls is reduced by 2 438 gas, and the deployment price rises by 143 278.

In each row, one Fixed variant passes all 57 queries. Call forecast is used only in compilation. Cost columns are expressed in gas.

| Forecast | Libra | Byte of execution | Deployment | 57 calls | Totally. |
| ---: | --- | ---: | ---: | ---: | ---: |
| 100 | Equals | 1 378 | 397 225 | 2 409 350 | 2 806 575 |
| 100 | By frequency. | 1 378 | 397 225 | 2 409 350 | 2 806 575 |
| 100 000 | Equals | 2 044 | 540 503 | 2 406 912 | 2 947 415 |
| 100 000 | By frequency. | 2 044 | 540 503 | 2 406 912 | 2 947 415 |

When predicting 100 calls, the compiler compares the placement of a common read block in `addLiquidity` and `removeLiquidity` after calculating the transition addresses. Previously, he had chosen the more frequent `removeLiquidity`. The version with the input to `addLiquidity` was three bytes shorter. This saved the 648 gas during deployment and another 5 on a series of calls. Five `addLiquidity` calls in total fell on the 77 gas, seven `removeLiquidity` went up in price on the 72. Weights take into account the number of requests to the method. They do not specify which requests will end in revert or which will reach the last state record.

In the 100 000 forecast, both builds yielded the same bytecode. Regarding the option with 100 calls and equal weights, the savings were 2 438 gas. Of these, 1 334 accounts for liquidity transactions, 614 for exchanges, 226 for reads and 264 for transfers of shares and allowances.

## Comparison with other compilers

For each criterion, [best-build](competitors.tsv) is taken for the entire scenario from [mainline](../strict/settings.tsv) with the same static call check. The difference is equal to the cost of the benchmark minus the cost of Fixed with the 100 000 forecast. A positive value means savings for Fixed.

| Compiler | Minimum calls. | Difference | Minimum deployment | Difference |
| --- | ---: | ---: | ---: | ---: |
| solc | 2 425 399 | +18 487 | 2 973 469 | +26 054 |
| Solar | 2 415 106 | +8 194 | 2 822 235 | −125 180 |
| Lithe | 2 427 898 | +20 986 | 3 001 463 | +54 048 |

The Solar has the best `v91` call code, at the total price of `v86`. Compared to the `v91` Fixed, the 100 000 forecast is cheaper in 55 calls from 57. Two `transferFrom` calls with unlimited allowance are more expensive on 59 and 70 gas. The 100 Fixed saves 5 756 gas on the sum of calls and wins in the 51 case.

In [second](../call/settings.tsv), standards behave differently for some static calls. Compared to the best builds of this series, the Fixed in the 100 000 forecast saves the 6 946 gas on calls and gives the 127 724 gas at the total price. In the 100 forecast, the savings are 4 508 and 13 116 gas, respectively.

## Verification and reproduction

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/share_pool_profiles.py) gets [frequency](inputs.json) over [57 requests](../strict/requests.json) selectors for 26 failures. The same queries are used to measure. This is a sensitivity test on one sample, without independently checking the forecast on another load.

The stand calls `hence.py certify` four times with `--engine fixed --trust native --optimize --allow-constructor-suffix --pair-scope` parameters, changing `--expected-calls` and `--call-weight`. Weights in frequency pass only the number of calls of each method. The separate `--call-history` flag also allows for [license-free](../unlimited/README.md)’s share, which can change bytecode over long-term use. On a pure Anvil Cancun, the booth compares the ABI, assumptions, queries, and hash of the observed history with the main series. The original build also checks the bytecode match and all [receipt](gas.tsv). The [Settings table](settings.tsv) shares successes and failures. [limitations of the certificate](../README.md#verification-and-limits-of-the-result) is saved, including `Coverage.SupportedSeries` for external calls.

To reassemble the four profiles and compare with the saved results of the standards, execute the command from the root of the project.

```sh
python3 -B bench/share_pool_profiles.py --check
```

For an independent recalculation of the standards, run both [mainstand](../README.md#reproduction) commands.
