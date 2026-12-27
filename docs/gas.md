# Gas

Hence does not always win, and with large contracts it loses clearly. The calls of 3pool cost 39 % more gas than the best reference and its deployment 153 % more. For the market of Uniswap V1 it is 7 % and 78 %. The largest loss in a single call is 52,629 gas, for adding one coin to 3pool, which is 58.5 % more. In percent the largest is 149.7 %, for `ramp_A` of 3pool, and five of its six exchanges cost about 60 % more. Hence is cheaper in 5 of 30 calls of 3pool and in 2 of 27 of the market.

This page shows what verified packages cost next to the best builds of three other compilers.

The numbers are from commit `533e1899a`. The compiler of this release makes the same bytecode for these contracts. On the earlier commits `115e90086`, `e6b08aa1d`, `3a1acdc49`, `6e295e9ee` and `108c356be` they were the same.

<!-- gas-table -->

| History | Hence | solc | Solar | Lithe | Hence minus best |
| --- | ---: | ---: | ---: | ---: | ---: |
| Token, deployment | 197,685 | 250,536 | **192,005** | 197,144 | +5,680 (+3.0 %) |
| Token, 47 calls | 1,449,044 | 1,424,089 | **1,415,066** | 1,417,661 | +33,978 (+2.4 %) |
| Token, 47 calls, none of zero | **1,472,404** | 1,481,746 | 1,472,584 | 1,475,840 | −180 (−0.01 %) |
| Allocation, deployment | 93,862 | 102,228 | **93,442** | 96,581 | +420 (+0.4 %) |
| Allocation, 18 calls | **451,434** | 452,331 | 451,526 | 451,562 | −92 (−0.02 %) |
| Uniswap V1 market, deployment | 1,335,469 | 1,180,329 | **752,034** | 1,055,681 | +583,435 (+77.6 %) |
| Uniswap V1 market, 27 calls | 1,703,035 | 1,607,766 | **1,587,382** | 1,606,149 | +115,653 (+7.3 %) |
| Uniswap V1 factory, deployment | 1,380,959 | – | – | – | – |
| Uniswap V1 factory, 6 calls | 2,752,610 | – | – | – | – |
| 3pool, deployment | 3,807,030 | 2,147,655 | **1,501,966** | 1,965,610 | +2,305,064 (+153.5 %) |
| 3pool, 30 calls | 2,509,862 | 1,841,142 | **1,801,777** | 1,812,925 | +708,085 (+39.3 %) |

| Single calls | Hence is cheaper | Hence costs more | Largest gain in gas | Largest loss in gas |
| --- | ---: | ---: | ---: | ---: |
| Uniswap V1 market | 2 of 27 | 25 of 27 | −273 (−0.5 %) in `transfer approved shares` | +10,787 (+13.2 %) in `tokenToTokenSwapOutput` |
| 3pool | 5 of 30 | 25 of 30 | −8,497 (−9.9 %) in `withdraw_admin_fees` | +52,629 (+58.5 %) in `add one coin` |

The factory has no reference. Its `createExchange` cost 1,337,545 gas, with the creation of the market. The frame of the factory used 124,070 of it, and its bound is 124,070.

Measured at `533e1899a`. Every package was verified first, and no frame used more gas than its proved bound.

<!-- /gas-table -->

The lowest number of each row is in bold. For every number of a compiler we take its cheapest build, so the numbers of one column can come from different settings.

## Where Hence loses

What you can do in a specification stands in [Specifications that cost little gas](little-gas.md). These are the losses of the compiler:

* **Transfers of zero.** The first history of the token contains them on purpose. The cheapest references do not touch the storage when nothing moves, and Hence does. This makes up most of the difference of 33,978 gas. In the row "none of zero" these calls move one unit instead.
* **Values that never change.** At the revision of the tables, what the constructor sets, such as the token of a Uniswap market, lay in the storage. The references have it in the code. The first read in a call costs 2,100 gas. Now the compiler puts such fields into the code too, except in a contract with [upgrades](reference/upgrades.md).
* **Small values.** At the revision of the tables every field had a storage slot of its own. The references of 3pool keep several small values in one slot, so a call reads and writes fewer slots. This makes up most of what Hence loses there in an exchange. Now the compiler lets fields share a slot if their types and invariants limit them enough. A contract with [upgrades](reference/upgrades.md) still has a slot for each field, and so has every build with [`--apart`](cli.md#build-a-package). 3pool is built that way until its proof is complete with shared slots.
* **Long formulas.** Each round of a search for a root needs more instructions than in the references. The code also contains some large formulas several times, which makes the deployment of 3pool expensive.

## What is compared

| | |
| --- | --- |
| Contracts | [Token](../examples/fixed/Token.hence), [Allocation](../examples/auto/Allocation.hence), the [market](../examples/core/uniswap/Exchange.hence) and the [factory](../examples/core/uniswap/Factory.hence) of Uniswap V1 and [3pool](../examples/core/ThreePool.hence), each verified before it is measured |
| Tokens that they trade | The market and 3pool move a simple token compiled by solc, the same for Hence and for the references. Its gas is in the numbers of all of them. The theorem about 3pool holds only with [our own Token](../examples/core/README.md#other-contracts-that-they-call), so here it is measured and not proved with these coins |
| References | The same behavior in [Solidity and Lithe](../bench/core), with several storage layouts for the token and Allocation. solc and Solar compile each with 8 settings. The factory has none |
| Unequal references | The market in Solidity and Lithe refuses amounts from 2^122 on, and 3pool the ramps that end at 2^56 seconds or later. That 3pool is also correct only while block times are below 2^56. Some products of the 3pool in Solidity also wrap if there are about 2^156 shares or more, which the pool cannot reach alone. An equal contract would cost more, so Hence would lose less against it. We did not measure how much |
| Machine | A pinned Anvil with the rules of Cancun. Gas is that of the receipts, with the 21,000 of each transaction |
| Check | All images have to give the same results, events and balances. For the token and Allocation a model with exact numbers says which |

Run it in a checkout. The second command compiles the engine:

```sh unrun
python3 -B bench/toolchain.py
python3 -B scripts/core_native.py
python3 -B bench/core_packages.py --build token allocation --table
```

This took 16 minutes on four processors of a busy machine. Without the two names the last command measures all five contracts. Their proofs take hours.

Every package also states a gas bound for each method, which is proved. The comparison repeats the calls of the token and of Allocation with exactly this much gas and requires the same results. The market, its factory and 3pool call other contracts, whose gas is not in the bound. There it follows each instruction and requires that the contract itself uses no more than its bound. This compares only what the histories call. The packages of the token, Allocation, the market, its factory and 3pool have 89 bounds together, one for each method, getter and constructor. The LP token of 3pool is not part of the comparison. 25 of the 89 belong to entries that the histories do not call: 23 getters of the market and of 3pool, and the constructors of the token and of Allocation, whose deployment is measured as a whole.
