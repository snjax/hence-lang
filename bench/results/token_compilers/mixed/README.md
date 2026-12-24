# Jump destination widths in Token

On both Anvil Cancun series, the `--mixed-jumps` flag saves the **816 gas during Token deployment**. All 47 calls in each series cost the same as the flagless version. The dispatcher kept the selectors order. He recorded four transition addresses through `PUSH1`, two through `PUSH2`. The four bytes saved give 800 gas when writing the code and 16 for the transaction data. Both instructions have the same execution price.

## Two loads

[First series](../strict/requests.json) includes seven zero translations from 31 attempts `transfer` and `transferFrom`. In [second](positive.json), the sum of each of these seven queries is one. Addresses, senders, order of operations, amounts of permits and initial conditions match. Due to changes in balances and permits, six calls have changed status. In the first series, 36 operations took place, in the second 34. Compare the builds within one series. The difference between series includes changes to subsequent operations.

| Assembly of Fixed | Creation/execution, byte | Deployment | One, calls. | The first one. | Two, calls. | The second one. |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| wide0 | 521 / 477 | 201 288 | 1 459 663 | 1 660 951 | 1 477 135 | 1 678 423 |
| mixed0 | 517 / 473 | 200 472 | 1 459 663 | 1 660 135 | 1 477 135 | 1 677 607 |
| wide20 | 536 / 492 | 204 534 | 1 419 473 | 1 624 007 | 1 477 916 | 1 682 450 |
| mixed20 | 532 / 488 | 203 718 | 1 419 473 | 1 623 191 | 1 477 916 | 1 681 634 |

All four builds use [gateway](../direct/README.md), `--expected-calls 100`, and [self-weight](../sweep/README.md) on the frequency of methods in these 47 queries. The number in the title predicts the percentage of zero transfers. For the first series, the 20% forecast is more profitable, for the second 0%. This choice is made after the measurement.

[Profile matrix](profiles.tsv) covers eight call number forecasts, two zero transfers and four weight sets. Of the 64 settings, 42 gave a gain of four bytes and 816 gas for deployment. 22 also retained the same index table bytecode. First, the compiler estimated the difference in the cost of deployment and method selection. The booth then re-generated all 16 of the different execution code variants without a profile and checked both histories in Anvil. Each measurement confirmed an estimate of deployment savings. The flag has not changed the cost of any call, so for each series in the table there is only one column of the cost of calls.

The four variants above have passed Lean's additional validation. For the other twelve dimensions, they are used only to select a profile. In each series, one of the certified builds gave the minimum amount among all 16 variants. At the price of the calls, there were cheaper index tables with the results of 1 419 115 and 1 476 693, but their deployment cost 235 240 and 231 350 gas, respectively.

## Comparison with other compilers

The booth reassembles [98 settings](../strict/settings.tsv) solc, Solar and Lithe and executes 57 different pairs of creation and execution code on both loads. Below, for each compiler, a build with a minimum amount for deployment and calls in this series is selected. The Fixed is limited to the four options above.

| Series | Assembly | Deployment | Calls | Totally. |
| --- | --- | ---: | ---: | ---: |
| First first | Solar v50 | 200 221 | 1 419 046 | 1 619 267 |
| First first | Fixed mixed20 | 203 718 | 1 419 473 | 1 623 191 |
| First first | Lithe v37 | 208 818 | 1 420 916 | 1 629 734 |
| First first | solc v48 | 274 314 | 1 430 509 | 1 704 823 |
| Second | Solar v21 | 193 301 | 1 477 591 | 1 670 892 |
| Second | Fixed mixed0 | 200 472 | 1 477 135 | 1 677 607 |
| Second | Lithe v09 | 202 768 | 1 480 352 | 1 683 120 |
| Second | solc v19 | 252 054 | 1 486 980 | 1 739 034 |

Fixed is inferior to Solar in sum to 3 924 and 6 715 gas. For the price of one call, Solar wins v56 in both series with 1 418 290 and 1 475 808 results. These results relate to this set of queries and compilation options. See [sum](totals.tsv), [first-line](strict.tsv) and [second](positive.tsv) by transaction.

## Boundaries of verification

[strictness](../README.md) is being used. All contracts are local. The track of each measured transaction is checked for no embedded calls. All versions retain the early STATICCALL exclusion on properly decoded modifying operations, including a lack of funds. The stand compares status, return data, events, balances and permissions. The arbitrary contexts of `DELEGATECALL` are not checked. Additional design checks, ABI and STATICCALL are not included in the price. Results include the base transaction price, data and gas returns.

For direct entry, the Lean checks for no external calls and free locking in an achievable history. In this area, reentrancy through a callback is not possible. A local direct-entry token can be [pool](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/README.md#pool-and-two-tokens-from-dsl) via `link-roles --peer`, where the client and all vendors store balances and permissions. In such a history, Lean tests the freedom to block the token from the moment the client is deployed. Calls through the pool are not included in the measurements. For the client, `--token`, `upgrade`, and `--gas`, use a regular lock-check input.

For four Fixed packages, the script runs `certify` and independent `verify` without a profile. `--trust native` and `--allow-constructor-suffix` are used. PairScope verifies the separation of address-pair keys for 47 of the original queries and seven modified variants. There is no claim that there are no collisions for arbitrary keys. Gas prices are obtained from receipts. [bytecode hashes and checks](inputs.json) is tied to the inputs of both scenarios.

## Repetition

From the root of the repository with Lean and Python installed

```sh
python3 -B bench/toolchain.py
python3 -B bench/token_mixed.py --check
```

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/token_mixed.py) repeats build and both runs. The `--write` option only updates files in this series.
