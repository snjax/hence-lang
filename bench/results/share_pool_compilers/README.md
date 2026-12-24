# Transferred shares of SharePool

[SharePool](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/SharePool.lean) adds four methods to [PoolShares](../pool_shares_compilers/README.md). The owner can transfer the shares himself or allow them to be written off to another address. The recipient may withdraw the corresponding portion of both reserves. The 13 pool has two events and two external tokens.

On deployment and 57 calls **Fixed saves 15 660 gas relative to Solar**, 166 894 relative to solc and 194 888 relative to Lithe. On the calls themselves, the advantage relative to the best assembly of Solar on this indicator is 5 756 gas (0,24%). The Fixed is cheaper in 51 and more expensive in six. [Separate series](profiles/README.md) shows the effect of predicting the number of calls and weights of methods.

## Basic comparison

| Gas on receipts Anvil Cancun | Fixed | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: |
| Deployment | 397 225 | 546 310 | 404 011 | 571 647 |
| 26 Attempts to Introduce or Withdraw Liquidity | 1 362 003 | 1 370 577 | 1 366 841 | 1 372 157 |
| 4 Attempts to Exchange | 229 692 | 230 882 | 230 128 | 232 028 |
| 10 reads | 267 035 | 269 620 | 267 230 | 269 835 |
| 17 Share Transfers and Permission Changes | 550 620 | 554 083 | 550 907 | 553 782 |
| 31 Successful Call | 1 603 339 | 1 612 352 | 1 606 724 | 1 615 391 |
| 26 failures | 806 011 | 813 047 | 808 382 | 812 387 |
| All 57 calls | 2 409 350 | 2 425 399 | 2 415 106 | 2 427 898 |
| Deployment and 57 Calls | 2 806 575 | 2 973 469 | 2 822 235 | 3 001 463 |

In each line, [minimum](strict/minima.tsv) is selected for one executable code for the entire group. You can't add the minimums of different rows.

- The Solar `v86` gives the minimum total value among the benchmarks. The creation and execution code takes 1 498 and 1 408 bytes versus 1 452 and 1 378 on Fixed. The Fixed saves 6 786 gas on deployment and 8 874 on calls. Of the 57 calls, Fixed is cheaper in 50 and more expensive in seven.
- The Solar `v91` gives a minimum of the standards for all calls. Fixed saves 4 838 gas on liquidity, 436 on exchanges, 195 on reads and 287 on transfers of shares and changes in permissions. Of the six losses, five are on `transferFrom` and one on `quoteX`. The biggest loss is 91 gas at unlimited allowance.
- If you choose the best result among all the competitors for each call, Fixed wins 46 times and loses 11 times.

The [Settings](strict/settings.tsv) contains the deployment price and the sums for each build. [Receipts](strict/gas.tsv) includes read transactions, calls to both ERC-20s, and gas returns. The [splitting](strict/phases.tsv) has been a successful call. To `marketExecution`, add `erc20Execution`, the base transaction cost, and calldata, then subtract `refund`. [manifesto](strict/inputs.json) captures versions, ABI and hashes.

In `addLiquidity`, after the last external call, the common state recording unit now goes just behind the stack preparation code. The compiler removed `PUSH2` and `JUMP`, reducing the executable code by four bytes. Compared to the previous assembly in 1 382 bytes, the deployment fell in price by 864 units of gas. In both successful `addLiquidity` calls, the last phase fell by 11 units. The cost of the remaining 55 calls remained the same.

## The Price of Equal Behavior in a Static Call

After checking ABI and locking, Fixed executes `TSTORE(0, 0)` before checking the balance or limit in `transfer` and `transferFrom`. In the main series, all standards do the same. Outside the meter, the stand calls `transfer(0, 1)` from the contract without shares through `STATICCALL` with 50 000 gas. All builds end with an exception and consume all 50 000. In `approve`, all builds move to `SSTORE` without additional writing. A static call with the right arguments exhausts the entire budget even at zero sum. Incomplete data and non-zero senior address bits result in an empty revert in the ABI verification step.

The [second](call/settings.tsv) Fixed is the same. The standards have a lock check saved, and the early record is removed. With a lack of shares, the static call then reaches `REVERT` and returns the unused gas. In normal transactions, the results matched, including unsuccessful calls. In the Solar `v86`, deleting early writing saves 1 296 gas on creation and 1 248 on 12 translation calls. The Fixed saves 13 116 gas over the entire scenario relative to the Solar `v86` and 4 508 gas for calls relative to the Solar `v91`.

- [Minimums of the second series](call/minima.tsv)
- [Receipts](call/gas.tsv), [breakdown](call/phases.tsv) and [manifesto](call/inputs.json)

## Conditions of measurement

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/liquidity_compilers.py) in each series checks 147 settings and runs 93 different pairs of creation and execution code. For Fixed, 100 calls with equal weights of methods are predicted. For solc and Solar, three storage options, three address loading methods, four `runs` values, and two compilation modes are checked. Lithe uses a nested table and two loading methods to compile Prague. All builds run on the Cancun. The benchmarks use PoolShares source codes and add-ons for [Solidity](../../fixed_profile/SharePool.sol.part), [Direct access to permits](../../fixed_profile/SharePool.pair.sol.part), and [Lithe](../../fixed_profile/SharePool.lithe.part).

When updating the `--optimize` profile in both series, all benchmarks were reassembled. The hashes of the creation and execution code coincided with the previous measurement. The Anvil retested the Fixed and two builds of each competitor with a minimum for calls and a minimum for the entire scenario. The remeasured gas cost at the benchmarks coincided with the stored gas cost for each request and phase. For the rest of the builds, the original receipts are retained.

[First 34 calls](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_pool_shares_evm.py) checks two deposits, rounding, exchanges, bounces and reopening the pool. [The next 23](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/share_pool.py) includes a transfer to itself, lack of balance with sufficient allowance, change and exhaustion of permission, unlimited limit, revert to the former owner, full withdrawal of the recipient and a new contribution. Return values, events, balances, permissions and child calls with their cost are checked. The volume of gas transferred to the child call may differ. Deployment and preparation of tokens are excluded from the results.

Outside the measurement, reentrancy into reading and writing methods, overflows in the calculation of the contribution, incorrect arguments and calls with non-zero ETH are checked. The `--allow-constructor-suffix` option allows additional data after two addresses. All builds accept an extra zero byte and reject shortened input, matching addresses, and non-zero senior bits. When measured, exactly 64 bytes of arguments are transmitted.

## Verification and limits of the result

The basic package contains the Method Certificate and [PairHistory.Total](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/PairHistory.lean). Once successfully created, it links the execution of bytecode to a model for finite sequences of direct calls. Seven additional facts are verified via Lean Native. `LP.Separate` requires different storage keys for different pairs of addresses in the selected area. `PairHistory.Covers` requires all permission requests to be included. External tokens are described via ABI with confirmation of exactly one word `true` for transfers. The `Coverage.SupportedSeries` condition for child calls remains.

For the [57 measured queries](strict/requests.json), a separate `PairScope.lean` certificate checked for key sharing and area coverage in any order and number of repetitions. It verifies eight facts through the Lean Native, including seven from the base pack. The basic package coincided with the measurement package. The list excludes the creation, preparation of tokens and auxiliary reads of the state. It does not provide a global guarantee of the absence of conflicts. There is no proof of the economic properties of tokens, the equivalence of standards at arbitrary inputs, or the minimum gas cost.

## Reproduction

From the root of the [tool-bound](../../README.md) project, it is possible to assemble and test each series independently.

```sh
python3 -B bench/liquidity_compilers.py --share-pool --check
python3 -B bench/liquidity_compilers.py --share-pool --call-only --check
```

To check the key area and reuse the base package in both series, run the following commands with a free output directory.

```sh
python3 -B scripts/hence_alpha.py certify examples/fixed/SharePool.lean .work/Scope57 \
  --engine fixed --trust native --allow-constructor-suffix --optimize --expected-calls 100 \
  --pair-scope bench/results/share_pool_compilers/strict/requests.json
python3 -B bench/liquidity_compilers.py --share-pool --package .work/Scope57/package --check
python3 -B bench/liquidity_compilers.py --share-pool --call-only --package .work/Scope57/package --check
```
