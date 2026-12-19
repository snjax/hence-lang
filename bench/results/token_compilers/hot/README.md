# Token with a large number of calls

To predict 100 000 calls, the compiler selected individual translation handlers and ready-made constants to access the permission table. Gas savings on calls relative to Solar v56 were 281 units in [first-line](strict.tsv) for hot20 and 98 units in [second](positive.tsv) for hot0. In both series, deployment and 47 calls together are cheaper than the [past-short assembly](../indexed/README.md).

## Measurements Anvil Cancun

On the same Token, 47 transactions in each series are measured. The 100 000 forecast is only about optimization. In the first series, seven zero transfers, in the second for the same queries, the amount is replaced by one. The numbers 0 and 20 represent the forecast of the percentage of zero transfers. The weights of the methods are derived from the first series, and a favorable prognosis for each series is selected after the measurement.

| Assembly | Creation/execution, byte | Deployment | One, calls. | The first one. | Two, calls. | The second one. |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| indexed0 | 487 / 443 | 193 984 | 1 458 990 | 1 652 974 | 1 476 490 | 1 670 474 |
| shift0 | 641 / 597 | 227 240 | 1 458 380 | 1 685 620 | 1 475 924 | 1 703 164 |
| hot0 | 690 / 646 | 237 118 | 1 458 166 | 1 695 284 | 1 475 710 | 1 712 828 |
| indexed20 | 502 / 458 | 197 230 | 1 418 907 | 1 616 137 | 1 477 271 | 1 674 501 |
| shift20 | 657 / 613 | 230 702 | 1 418 414 | 1 649 116 | 1 476 785 | 1 707 487 |
| hot20 | 703 / 659 | 239 926 | 1 418 009 | 1 657 935 | 1 476 304 | 1 716 230 |

The [compiler](../mixed/totals.tsv) has the cheapest calls on the Solar v56. Deployment costs 205 629, 1 418 290 and 1 475 808 calls. The best sums for deployment and 47 calls showed Solar v50 in the first series (1 619 267) and Solar v21 in the second (1 670 892). The profile of hot20 is inferior in sum to the first on 38 668 gas, hot0 to the second on 41 936. With one fixed forecast, we are also inferior to the Solar v56 on calls from one of the two series.

If the average call savings continue, the additional 42 696 hot20 deployment gas relative to indexed20 will pay off for about 2 235 calls from the first series. For hot0 versus indexed0 in the second series, it is 43 134 gas and 2 600 calls. It's linear extrapolation. Repeating the same transactions in the changed state can give different results.

## What's changed in the code?

Indexed profile uses 100 expected calls, shift and hot use 100 000. The shift is off `--compact-indexed`. In hot, it is included, as in indexed. The difference **hot minus shift** at the same frequency shows the last columns of the tables. It includes the following changes.

* For each reference to an ordered pair, the compiler evaluates the replacement of `PUSH1 1 PUSH1 161 SHL` by `PUSH21`. This is 17 extra bytes and saving 6 units of gas in execution. In these builds, the replacement pays off according to the forecast in three methods. The compiler then compares the cost of the full bytecode variants with the movement of the blocks.
* The maximum allowance check uses [divisor](../indexed/README.md), which reduces the code by 2 bytes and saves another 2 units of gas when calculating the debit.
* In hot20, the zero `transferFrom` goes to record the `transfer` event before using the hash memory. The non-zero path no longer stores the parameters of two different event data windows on the stack. This reduces the code by 3 bytes and saves 4 gases on zero and 14 on successful non-zero allowance translation, including self-translation. Balance checks and both balance changes are retained for non-zero transfers. The costs of individual calls take into account the returns of gas.

## Verification and reproduction

`certify` with `--trust native` verifies code and direct histories from successful creation. Key separation is justified for pairs of 54 queries of two series. For other couples, you need a separate proof. The `verify` command checks the main package without a prediction. Gas costs are derived from receipts. Events, bounces, returns, and status are checked against previous histories. Additional ABI checks and static calls are not included in 47 transactions.

After [check-ups of previous series](../indexed/README.md) from the root of the project

```sh
python3 -B bench/token_debits.py --hot-indexed --check
```

The command repeats the four builds and checks the [hashes](inputs.json) and the measurements, and `--write` instead of `--check`, only this folder updates.
