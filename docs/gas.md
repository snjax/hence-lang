# Gas

One transaction can get cheaper while another gets more expensive. The first table sums actual receipts for each contract. The second compares successful calls of the market and the pool with the cheapest reference for each call. The [3pool regression check](#3pool-regression-check) also measures the cost of reverts and a separate history dominated by trades and quotes.

## Verified packages

Beta.4 uses the per-key layout described in [state](reference/state.md#where-the-values-are-stored). The [regression check](#3pool-regression-check) compares the same 3pool workloads across versions.

<!-- gas-table -->

| History | Hence | solc | Solar | Lithe | Hence minus best |
| --- | ---: | ---: | ---: | ---: | ---: |
| Token, deployment | **186,756** | 250,536 | 192,005 | 197,144 | −5,249 (−2.7 %) |
| Token, 47 calls | **1,406,725** | 1,424,089 | 1,415,066 | 1,417,661 | −8,341 (−0.6 %) |
| Token, 47 calls, none of zero | **1,470,597** | 1,481,746 | 1,472,584 | 1,475,840 | −1,987 (−0.1 %) |
| Allocation, deployment | 96,153 | 100,056 | **91,714** | 94,415 | +4,439 (+4.8 %) |
| Allocation, 18 calls | 420,019 | 409,781 | **408,786** | 414,987 | +11,233 (+2.7 %) |
| Uniswap V1 market, deployment | 1,181,228 | 1,180,329 | **752,034** | 1,055,681 | +429,194 (+57.1 %) |
| Uniswap V1 market, 27 calls | 1,620,361 | 1,607,766 | **1,587,382** | 1,606,149 | +32,979 (+2.1 %) |
| Uniswap V1 factory, deployment | 1,307,396 | – | – | – | – |
| Uniswap V1 factory, 6 calls | 2,459,836 | – | – | – | – |
| 3pool, deployment | 2,077,859 | 2,147,655 | **1,501,966** | 1,965,610 | +575,893 (+38.3 %) |
| 3pool, 30 calls | 1,778,503 | 1,796,778 | **1,759,730** | 1,812,925 | +18,773 (+1.1 %) |
| 3pool, 39 calls, including refusals | 2,029,077 | 2,061,604 | **2,015,172** | 2,068,962 | +13,905 (+0.7 %) |
| 3pool, 100 calls, busy | **6,921,116** | 7,094,343 | 6,987,372 | 7,247,956 | −66,256 (−0.9 %) |

| Single calls | Hence is cheaper | Hence costs more | Largest gain | Largest loss |
| --- | ---: | ---: | ---: | ---: |
| Uniswap V1 market | 3 of 27 | 24 of 27 | −238 (−0.4 %) in `transfer approved shares` | +3,794 (+5.0 %) in `tokenToExchangeSwapOutput` |
| 3pool | 15 of 30 | 15 of 30 | −4,782 (−16.8 %) in `revert_transfer_ownership` | +22,213 (+46.8 %) in `commit_transfer_ownership` |

The factory has no reference. Its `createExchange` cost 1,191,158 gas, with the creation of the market. The frame of the factory used 123,982 of it, and its bound is 123,982.

Measured for beta.4. Every package was verified first, and no frame used more gas than its proved bound.

<!-- /gas-table -->

The lowest number of each row is in bold. For every number of a compiler we take its cheapest build, so the numbers of one column can come from different settings.

## 3pool regression check

The [ThreePool](../examples/core/ThreePool.hence) specification is unchanged from beta.2. That release used `--clock 64 --apart --no-estimates`. At `e2ef91fae` only `--clock 64` remained. The current build uses the full EVM timestamp range and accepts the full ABI range for a ramp end, subject to the contract's own conditions. The compiler can start a search near an estimated root. The verifier still requires the exact integer optimum. Runtime size fell from 16,332 bytes in beta.1 to 9,874 in beta.2 and 9,156 at `ccb163137`.

The intermediate build at `455ec36fe` supplied the initial budgets. That row measures an unverified image.

| Image | Deployment | 30 successful calls | All 39 calls | 100 calls, busy |
| --- | ---: | ---: | ---: | ---: |
| Hence 0.1.0-beta.1 | 3,807,030 | 2,509,862 | 2,822,111 | 10,127,121 |
| Hence `455ec36fe` | 2,750,838 | 2,407,015 | 2,712,609 | 9,576,883 |
| Hence 0.1.0-beta.2 | 2,299,171 | 2,315,957 | 2,614,363 | 8,921,065 |
| Hence `e2ef91fae` | 2,124,408 | 1,922,701 | 2,185,174 | 7,401,629 |
| Hence `16d168154` | 2,101,676 | 1,919,405 | 2,181,153 | 7,372,099 |
| Hence 0.1.0-beta.3 | 2,082,496 | 1,834,007 | 2,087,558 | 7,088,486 |
| Hence 0.1.0-beta.4 | 2,077,859 | 1,778,503 | 2,029,077 | 6,921,116 |
| Solar `gas/10000/tight` | 1,697,372 | 1,759,730 | 2,015,172 | 6,987,372 |

The first two call columns overlap. The nine expected reverts cost 298,406 gas in beta.2 and 250,574 in beta.4. The busy history starts with a fresh pool and includes [90 quotes and trades](../bench/core/pool-busy.json) with amounts in raw coin units. Each row uses one image throughout. Solar's smallest deployment costs 1,501,966 gas with `size/1`. The `tight` variant was added after beta.1.

The [optimizer studies](../bench/studies/README.md) measure each change on a small contract and then on the pool. In beta.3, packing the two ramp times beside parameters they are read with cuts cold reads on the busy history from 517 to 397. A time that exceeds the compact representation uses a separate word. Writing that word can make an individual `ramp_A` more expensive. The study includes measurements at the representation boundary.

The boundary matters even when transactions in a benchmark never reach it. The constructor's `killDeadline` can take 257 bits. The compiler keeps both parts. The events in `commit_new_fee` and `commit_transfer_ownership` must encode `now + 3 * day` in a single ABI word. If the sum exceeds `uint256`, the specification requires a revert. The report lists this as `result-width` for both methods.

Why leave alpha.3 out? Its rounding gives different results on 20 of the 48 extra quote checks. Even a difference of one unit can change later balances. These checks use an exact integer model and do not add transactions to the gas totals.

The [budget file](../bench/core/pool-gas.json) pins the baseline creation digest and four independent ceilings. A cheaper deployment cannot compensate for a more expensive history. Each history also has a digest of the requests and observations, including block times, call data, status, return data, events, ether movements and 31 watched reads after each transaction. This lets the compiler change its bytecode while the benchmark holds the workload fixed. Agreement on these examples alone gives no proof about other inputs.

After installing the [benchmark tools](#what-is-compared), run either command from the checkout.

```sh unrun
python3 -B bench/core_packages.py --build pool --unverified --table
python3 -B bench/core_packages.py --build pool --check-gas --table
```

The first command only compiles and measures. The second verifies the packages, checks the recorded histories and fails on any budget overrun. Both commands reject a difference in observed behavior against any reference. The release gas job reuses packages from the proof jobs. Only a full verified run can update the published table with `--write`.

For a breakdown by instruction, run the diagnostic tool on the same histories. It reports differences in answers and keeps going, so only compare costs after checking the answers. Use the directory of a verified package in place of `$POOL`.

```sh unrun
python3 -B bench/core_gas.py pool "current=$POOL" best=references --detail
python3 -B bench/core_gas.py pool-busy "current=$POOL" best=references --detail
```

## Finding redundant storage writes

`python3 -B bench/core_gas.py token now=tree:. --detail --out token.json` replays a local history and checks each written slot against its value in the blocks immediately before and after the call. Replace `token` with `pool` or `pool-busy` for the pool. The report counts the outer frame of successful calls. If a nested frame also writes the target's storage, the report marks the call as unclassified. The JSON lists storage instructions and external call boundaries in `accesses` for the outer frame. Each storage entry includes the program counter and slot, and completed `SLOAD` entries distinguish cold and warm reads. It records slot numbers in `writes.same` and `writes.restored`.

* **Same value** counts writes that leave the slot as it was immediately before that instruction.
* **Changes undone by return** counts value-changing writes to slots that finish at their initial value. A transfer to the sender can make two such writes and still reduce an allowance in a different slot.

These counts identify candidates for optimization. A callback might observe an intermediate value, a static call might have to fail, or the extra branch might cost more than it saves.

The following traces compare beta.2 with `ccb163137`. Counts include only instructions in the contract itself. Reads and writes include reverting calls. The last two columns classify writes in successful calls.

| History | SLOAD | SSTORE | Same value | Changes undone by return |
| --- | ---: | ---: | ---: | ---: |
| Token, 47 calls | 73 → 55 | 55 → 38 | 17 → 0 | 8 → 8 |
| 3pool, 39 calls | 238 → 156 | 77 → 49 | 11 → 4 | 0 → 0 |
| 3pool, 100 calls | 1,203 → 639 | 242 → 157 | 4 → 0 | 0 → 0 |

In the beta.3 image an exchange updates both a reserve and the fees accrued in that coin. Both fields fit in one word. The compiler combines their writes when moving the second update preserves what every read sees, including when two keys coincide. In the busy history the cost of reads and writes fell by 1,586,600 gas before refunds. The total saving after refunds was 1,832,579 gas. In the shorter history, `donate_admin_fees` still rewrites two unchanged words and repeated calls to `commit_new_fee` and `commit_transfer_ownership` rewrite one each.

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

Four transfers back to the sender still write the balance twice. A separate experiment checked address equality after the balance check. It saved 274 gas on a direct self-transfer and 266 on a delegated one, but added 36 gas to the usual transfer to an existing account, 44 to a partial spend and 9,728 to deployment. The default compiler omits this branch.

Both histories agree with the alpha.3 token and with Solar `gas/10000/tag-skip` on the observed results. Alpha.3 spent 1,467,465 and 1,484,937 gas on the two histories respectively, and Solar spent 1,415,066 and 1,472,584. Deployment is separate.

Run `python3 -B bench/core_packages.py --build token --table` to verify and measure the current token. To compare a built package with alpha.3 and see the storage costs, set `TOKEN` to the package directory and run the following in a checkout with the alpha.3 tag.

```sh unrun
for workload in token token-positive
do
  python3 -B bench/core_gas.py "$workload" "current=$TOKEN" \
    alpha=git:v0.1.0-alpha.3:bench/results/token_compilers/alpha/creation.hex best=references --detail
done
```

## Where Hence loses

[Specifications that cost little gas](little-gas.md) covers choices in the source. Three costs remain visible in the measurements.

* **Extra branches.** The shortcut for zero transfers adds a test even when an amount is positive.
* **Small values.** The compiler can [pack several fields into a slot](reference/state.md#where-the-values-are-stored). Some references use narrower limits on time and can pack more into a single word. Use [`--apart`](cli.md#build-a-package) to measure the cost of separate slots.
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
