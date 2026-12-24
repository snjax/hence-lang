# Gas

Hence does not always win. This page shows what verified packages cost next to the best builds of three other compilers, with the losses.

<!-- gas-table -->

| History | Hence | solc | Solar | Lithe | Hence minus best |
| --- | ---: | ---: | ---: | ---: | ---: |
| Token, deployment | 197,685 | 250,536 | **192,005** | 197,144 | +5,680 (+3.0 %) |
| Token, 47 calls | 1,449,044 | 1,424,089 | **1,415,066** | 1,417,661 | +33,978 (+2.4 %) |
| Token, 47 calls, none of zero | **1,472,404** | 1,481,746 | 1,472,584 | 1,475,840 | −180 (−0.01 %) |
| Allocation, deployment | 93,862 | 102,228 | **93,442** | 96,581 | +420 (+0.4 %) |
| Allocation, 18 calls | **451,434** | 452,331 | 451,526 | 451,562 | −92 (−0.02 %) |
| Uniswap V1 market, deployment | open | open | open | open | open |
| Uniswap V1 market, calls | open | open | open | open | open |
| Uniswap V1 factory, deployment | open | – | – | – | – |
| Uniswap V1 factory, calls | open | – | – | – | – |
| 3pool, deployment | open | open | open | open | open |
| 3pool, calls | open | open | open | open | open |

The token and Allocation were measured at `7c5e8acde`, each verified first. An open row has not been measured on the final package yet.

<!-- /gas-table -->

The lowest number of each row is in bold. For every number of a compiler we take its cheapest build, so the numbers of one column can come from different settings. They will be measured again for the release.

## Where Hence loses

* **Transfers of zero.** The first history of the token contains them on purpose. The cheapest references do not touch the storage when nothing moves, and Hence does. This makes up most of the difference of 33,978 gas. In the row "none of zero" these calls move one unit instead.
* **Values that never change.** What the constructor sets, such as the token of a Uniswap market, lies in the storage. The references have it in the code. The first read in a call costs 2,100 gas.
* **Small values.** Every field has a storage slot of its own. The references of 3pool keep several small values in one slot, so a call reads and writes fewer slots. This makes up most of what Hence loses in an exchange.
* **Long formulas.** Each round of a search for a root needs more instructions than in the references. The code also contains some large formulas several times, which makes the deployment of 3pool expensive.

## What is compared

| | |
| --- | --- |
| Contracts | [Token](../examples/fixed/Token.hence), [Allocation](../examples/auto/Allocation.hence), the [market](../examples/core/uniswap/Exchange.hence) and the [factory](../examples/core/uniswap/Factory.hence) of Uniswap V1 and [3pool](../examples/core/ThreePool.hence), each verified before it is measured |
| References | The same behavior in [Solidity and Lithe](../bench/core), with several storage layouts for the token and Allocation. solc and Solar compile each with 8 settings. The factory has none |
| Unequal references | The market in Solidity and Lithe refuses amounts from 2^122 on, and 3pool the times from 2^56 on. An equal contract would cost more, so Hence would lose less against it. We did not measure how much |
| Machine | A pinned Anvil with the rules of Cancun. Gas is that of the receipts, with the 21,000 of each transaction |
| Check | All images have to give the same results, events and balances. For the token and Allocation a model with exact numbers says which |

Run it in a checkout:

```sh
python3 -B bench/toolchain.py
python3 -B bench/core_packages.py --build token allocation --table
```

Without the two names it measures all five contracts. Their proofs take hours.

Every package also states a gas bound for each method, which is proved. The comparison repeats the calls of the token and of Allocation with exactly this much gas and requires the same results. The market, its factory and 3pool call other contracts, whose gas is not in the bound. There it follows each instruction and requires that the contract itself uses no more than its bound.
