# Gas

Hence does not always win. This page shows what verified packages cost next to the best builds of three other compilers, with the losses.

| History | Hence | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: |
| Token, deployment | 197,685 | 250,536 | **192,005** | 197,144 |
| Token, 47 calls | 1,449,044 | 1,424,089 | **1,415,066** | 1,417,661 |
| Token, 47 calls, none of zero | **1,472,404** | 1,481,746 | 1,472,584 | 1,475,840 |
| Allocation, deployment | 93,862 | 102,228 | **93,442** | 96,581 |
| Allocation, 18 calls | **451,434** | 452,331 | 451,526 | 451,562 |

The lowest number of each row is in bold. For every number of a compiler we take its cheapest build, so the numbers of one column can come from different settings. Measured on 24 December 2026. They will be measured again for the release.

## Where Hence loses

* **Transfers of zero.** The first history of the token contains them on purpose. The cheapest references do not touch the storage when nothing moves, and Hence does. This makes up most of the difference of 33,978 gas. In the row "none of zero" these calls move one unit instead.
* **Deployment.** The token costs 5,680 gas more to deploy than with Solar, and Allocation 420 more.
* **Large contracts.** The market of Uniswap V1 and 3pool are not in the table, because they are not finished. Their packages cost clearly more than the references so far.

## What is compared

| | |
| --- | --- |
| Contracts | [Token.hence](../examples/fixed/Token.hence) and [Allocation.hence](../examples/auto/Allocation.hence), each verified before it is measured |
| References | The same behavior in [Solidity and Lithe](../bench/core), with several storage layouts. solc and Solar compile each with 8 settings |
| Machine | A pinned Anvil with the rules of Cancun. Gas is that of the receipts, with the 21,000 of each transaction |
| Check | A model with exact numbers gives the result, the events and the balances after each call. Every image has to agree with it |

Run it in a checkout:

```sh
python3 -B bench/toolchain.py
python3 -B bench/core_packages.py --build token allocation --table
```

Every package also states a gas bound for each method, which is proved. The comparison repeats its calls with exactly this much gas and requires the same results.
