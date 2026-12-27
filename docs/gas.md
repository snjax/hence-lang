# Gas

One transaction can get cheaper while another gets more expensive. The first table sums actual receipts for each contract. The second compares each successful call with its cheapest reference. The [3pool regression check](#3pool-regression-check) also measures the cost of reverts and a separate history dominated by trades and quotes.

## Verified packages

The first two tables record beta.1. For the verified beta.2 pool and the same histories across compilers, see the [regression check](#3pool-regression-check).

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

## 3pool regression check

The beta.2 row uses the verified [ThreePool](../examples/core/ThreePool.hence) package with `--clock 64 --apart --no-estimates`. Its runtime is 9,874 bytes, down from 16,332 in beta.1. The intermediate build at `455ec36fe` supplied the initial budgets. That row measures an unverified image.

| Image | Deployment | 30 successful calls | All 39 calls | 100 calls, busy |
| --- | ---: | ---: | ---: | ---: |
| Hence 0.1.0-beta.1 | 3,807,030 | 2,509,862 | 2,822,111 | 10,127,121 |
| Hence `455ec36fe` | 2,750,838 | 2,407,015 | 2,712,609 | 9,576,883 |
| Hence 0.1.0-beta.2 | 2,299,171 | 2,315,957 | 2,614,363 | 8,921,065 |
| Solar `gas/10000/tight` | 1,697,372 | 1,759,730 | 2,015,172 | 6,987,372 |

The first two call columns overlap. The nine expected reverts cost 298,406 gas in beta.2. The busy history starts with a fresh pool and includes [90 quotes and trades](../bench/core/pool-busy.json) with amounts in raw coin units. Each row uses one image throughout. Solar's smallest deployment costs 1,501,966 gas with `size/1`. The `tight` variant was added after beta.1.

Why leave alpha.3 out? Its rounding gives different results on 20 of the 48 extra quote checks. Even a difference of one unit can change later balances. These checks use an exact integer model and do not add transactions to the gas totals.

The [budget file](../bench/core/pool-gas.json) pins the baseline creation digest and four independent ceilings. A cheaper deployment cannot compensate for a more expensive history. Each history also has a digest of the requests and observations, including block times, call data, status, return data, events, ether movements and 31 watched reads after each transaction. This lets the compiler change its bytecode while the benchmark holds the workload fixed. Agreement on these examples alone gives no proof about other inputs.

After installing the [benchmark tools](#what-is-compared), run either command from the checkout.

```sh unrun
python3 -B bench/core_packages.py --build pool --unverified --table
python3 -B bench/core_packages.py --build pool --check-gas --table
```

The first command only compiles and measures. The second verifies the packages, checks the recorded histories and fails on any budget overrun. Both commands reject a difference in observed behavior against any reference. The release gas job reuses packages from the proof jobs. Only a full verified run can update the published table with `--write`.

For a breakdown by instruction, run the diagnostic tool on the same histories. It reports differences in answers and keeps going, so only compare costs after checking the answers. These commands reproduce the baseline compiler options when run with a checkout of `455ec36fe` at `../baseline`.

```sh unrun
python3 -B bench/core_gas.py pool base=tree:../baseline,clock=64 best=references
python3 -B bench/core_gas.py pool-busy base=tree:../baseline,clock=64 best=references
```

## Finding redundant storage writes

`python3 -B bench/core_gas.py token now=tree:. --detail --out token.json` replays a local history and checks each written slot against its value in the blocks immediately before and after the call. Replace `token` with `pool` or `pool-busy` for the pool. The report counts the outer frame of successful calls. If a nested frame also writes the target's storage, the report marks the call as unclassified. The JSON records slot numbers in `writes.same` and `writes.restored`.

* **Same value** counts writes that leave the slot as it was immediately before that instruction.
* **Changes undone by return** counts value-changing writes to slots that finish at their initial value. A transfer to the sender can make two such writes and still reduce an allowance in a different slot.

These counts identify candidates for optimization. A callback might observe an intermediate value, a static call might have to fail, or the extra branch might cost more than it saves.

## Transfers of zero

In the current compiler a zero argument can bypass a storage update when simplification removes every effect and every check in that block. The event still runs, so a static call still fails. For [Token](../examples/fixed/Token.hence) the seven successful zero transfers in the first history each execute one `LOG3` and no `SLOAD` or `SSTORE`. The second history sends one unit in their place.

| Token | beta.2 | With the shortcut | Difference |
| --- | ---: | ---: | ---: |
| Runtime bytes | 487 | 513 | +26 |
| Deployment gas | 181,132 | 186,756 | +5,624 |
| Gas for 47 calls | 1,446,938 | 1,406,725 | −40,213 |
| Gas for 47 calls, none of zero | 1,470,298 | 1,470,597 | +299 |
| `transfer`, zero | 27,911 | 23,479 | −4,432 |
| `transferFrom`, zero with a finite allowance | 30,702 | 23,895 | −6,807 |
| `transfer`, existing recipient | 33,535 | 33,567 | +32 |

Of the 40,213 gas saved on the first history, 37,800 comes from fewer reads and 1,700 from fewer writes. A positive transfer to the sender still has to check the balance. A delegated transfer can also consume allowance even when both accounts are the same. An unconditional assignment such as `approve` may cost more if the compiler first loads the slot to compare values.

Both histories agree with the alpha.3 token and with Solar `gas/10000/tag-skip` on the observed results. Alpha.3 spent 1,467,465 and 1,484,937 gas on the two histories respectively, and Solar spent 1,415,066 and 1,472,584. Deployment is separate.

Run `python3 -B bench/core_packages.py --build token --table` to verify and measure the current token. To compare a built package with alpha.3 and see the storage costs, set `TOKEN` to the package directory and run the following in a checkout with the alpha.3 tag.

```sh unrun
for history in token token-positive
do
  python3 -B bench/core_gas.py "$history" "current=$TOKEN" \
    alpha=git:v0.1.0-alpha.3:bench/results/token_compilers/alpha/creation.hex best=references --detail
done
```

## Where Hence loses

What you can do in a specification stands in [Specifications that cost little gas](little-gas.md). These are the losses of the compiler:

* **Values that never change.** At the revision of the tables, what the constructor sets, such as the token of a Uniswap market, lay in the storage. The references have it in the code. The first read in a call costs 2,100 gas. Now the compiler puts such fields [into the code](reference/state.md#constructor) too.
* **Small values.** In beta.1 every field had a storage slot of its own. The references of 3pool keep several small values in one slot, so a call reads and writes fewer slots. The compiler now lets [small fields share a slot](reference/state.md#where-the-values-are-stored). The baseline above uses [`--apart`](cli.md#build-a-package), which disables sharing.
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
