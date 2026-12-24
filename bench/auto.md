# Comparison of scalar transitions

```sh
python3 bench/toolchain.py
python3 bench/auto_compare.py --check
```

The second command from the root of the project assembles the [Allocation](../examples/auto/Allocation.hence) and [Reserve](../examples/auto/Reserve.hence) through the [CLI](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/hence.md) with Lean validation. It then compiles implementations on Solidity and Lithe, runs them in local Anvil, and compares the result with [raw-measure](results/auto.json). To update your measurements after you change your optimizer, use `--write`. If packages are already collected in the `.work/auto/Allocation` and `.work/auto/Reserve` directories, you can add `--packages .work/auto`. In this case, CLI will run an independent `verify` for both packages.

## Comparable transitions

* [Allocation.sol](Allocation.sol) and [Allocation.lithe](Allocation.lithe) initialize the free remainder with the value of 10000. When placing the amount and fee in two separate accounts, the amount and the new balance are given by 10000. In DSL, the fee is defined from this invariant. For comparison, both layouts are used. Conventional versions store all three values. In versions with the `derived/` prefix, the script deletes the fee field and the entry into it. In all variants with two slots, the check restores the value of the balance and reserve fee. For `auto`, the location of the fields and the expression for recovery are taken from the verified `plan.json`.
* [Reserve.sol](Reserve.sol) and [Reserve.lithe](Reserve.lithe) store the occupied volume. `book` returns its new value. With `cancel`, the recording occurs before failure with a lack of funds. Therefore, the `STATICCALL` receives an exception on any properly encoded `cancel`, including an attempt to cancel overtime. In a normal transaction, revert restores the original state. An obvious failure of `book` with a lack of available volume occurs before recording.

Compilers use [fixation](toolchain.py). For each layout of each contract, there are eight solc variants, eight Solar variants, and one Lithe variant for the Prague target. All measurements are made in Cancun. The same pairs of bytecodes are combined in the `labels` field. One set of transactions is run once for each unique pair on the same source image.

## Reading the report

For each example, `initial` sets the initial values, `cases` contains the execution requests, the expected responses, the outcome of the static call, and the state after each transaction. `measurements` shows settings, field location, dimensions and SHA-256 bytecode. The `deploy` and `gas` contain the full gas cost of return receipts. The names `initial`, `first`, and `again` in `gas` denote reading before the first write and two consecutive records in different transactions.

The failure to create with 1 wei, actually installed code and 18 Allocation calls or 22 Reserve calls are checked. For each call, `eth_call`, receipt status and response or revert data from the track are compared. In addition, the absence of logs and nested calls, the values of stored fields, the balance of ETH and `available()` after the transaction are checked. At zero value in ETH, a separate `STATICCALL` is checked through a temporary caller code in `debug_traceCall` only before the transaction. For reference implementations on Solidity and Lithe, this is a test of a finite set of examples. Lean certificates refer to Hence package bytecode.

## Where to check CALLVALUE

`python3 bench/auto_dispatch.py --check` reassembles and validates both [Product](../examples/auto/Product.hence) and Allocation circuits. The results are being checked on [report](results/dispatch.json). In `fused` mode, a general non-zero payment check directs the request to a knowingly non-existent zero selector. In `local` mode, each method, via OR, combines a payment verification with its own withdrawal condition. Both options require a non-zero last selector byte. For `local`, all methods other than the latter must also test the minimum size of arguments.

| Contract | Schema. | Byte runtime | gas | First entry | Second entry |
| --- | --- | ---: | ---: | ---: | ---: |
| Product | local | 87 | 116 476 | 31 380 | 31 396 |
| Product | fused | 88 | 116 692 | 31 385 | 31 401 |
| Allocation | local | 79 | 92 514 | 48 590 | 31 490 |
| Allocation | fused | 78 | 92 296 | 48 595 | 31 495 |

In one method, the compiler selects `local` by default when the selector allows this circuit. For two methods, `local` requires an additional byte. On Allocation, the additional 218 gas creation pays off through the 44 successful call while saving 5 gas per call. To select this circuit manually, run `python3 scripts/auto.py examples/auto/Allocation.hence --out .work/LocalAllocation --router local`. The description of the location of the fields, including the calculated fee field, coincides in both builds.

## Early abandonment

```sh
python3 scripts/test_auto_denials.py
python3 scripts/test_auto_exits.py
python3 bench/auto_denials.py --check
```

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/auto_denials.py) collects the source before and after optimization, saving ABI, layout and dispatcher circuitry. For Redemption, the booth also collects variants from the `--router fused` and `--router local` through the [compiler](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/auto.py). They can be [play through CLI](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/auto/README.md). Each bytecode kit is independently verified in Lean. The same transactions are executed from a single Cancun Anvil image. [Report.](results/denials.json) contains the full gas cost on receipts, including cases of rise in price.

| Script | Do. | After |
|---|---:|---:|
| Redemption, the making | 142530 | 142746 |
| claim, success | 26520 | 26520 |
| claim, exceeded the limit | 23620 | 21493 |
| claim, exceeded balance | 23619 | 23645 |
| Claim, both conditions are violated | 23955 | 21853 |
| withdraw, success | 26350 | 26350 |
| withdraw, zero sum | 23451 | 21327 |
| Authority, creation | 105311 | 103163 |
| Authority, change of ownership | 28657 | 28647 |
| Authority, no access. | 23892 | 23890 |

In [Redemption](../examples/auto/Redemption.hence), both `claim` errors have the same answer. `withdraw` has different answers, but the zero sum is known to be no more than any Nat type remainder. This allows you to save a cold reading slot. If you refuse only on the remainder, you have to perform both checks. [Authority](../examples/auto/Authority.hence) simplifies comparisons with zero address and logical flag. In negative tests, the order of errors with different arguments and the error selector are changed to the permissible one for another branch. Lean must reject both substitutions.

### Comparison of Redemption with other compilers

On the [Solidity](Redemption.sol) and [Lithe](Redemption.lithe), early failures are written manually before remainder reading wherever it is compatible with error semantics. In each of the 24 scenarios, the booth checks the exact answer, including error data and behavior in a static context at zero payment, and checks all fields after the transaction. The comparison covers all 17 settings of the main stand. Each row has one fixed image for all operations.

The average is calculated from the first successful call of each of the five methods with the same weight: these are `initial`, `redeem`, `first`, `reserve` and `withdraw` transactions. JSON stores their sum, values for each transaction and all compiler variants.

| Compiler | byte | Creation | Average. | claim | claim over limit | withdraw | withdraw(0) | redeem(0) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| auto | 312 | 142746 | 25793,0 | 26520 | 21493 | 26350 | 21327 | 23416 |
| auto fused | 216 | 122090 | 25805,2 | 26515 | 21488 | 26397 | 21374 | 23389 |
| auto local | 225 | 124040 | 25802,2 | 26510 | 21483 | 26384 | 21361 | 23384 |
| solc viaIR 1 | 363 | 153864 | 25887,2 | 26646 | 21619 | 26399 | 21378 | 21415 |
| solc viaIR 10000 | 583 | 200121 | 25884,2 | 26643 | 21610 | 26396 | 21369 | 21412 |
| Solar gas 1 | 228 | 124764 | 25818,0 | 26564 | 21538 | 26350 | 21327 | 21368 |
| Solar gas 10000 | 244 | 128222 | 25811,4 | 26542 | 21516 | 26373 | 21350 | 21346 |
| Lithe Prague | 231 | 125548 | 25827,4 | 26531 | 21498 | 26416 | 21380 | 21278 |

For these five methods, a standard build selects an index by selector. It has the lowest average cost of a successful call among the verified images. The `local` compact scheme checks the payment along with the length of the arguments. The no-argument method is at the end of the chain, where payment verification is combined with the latest comparison. The cost of creating this image is lower than the best result of other compilers on 724 gas, and the average successful call is cheaper by 9.2 gases. With a different frequency of calls, the result may change.

The `redeem` has both errors empty. The scheduler combines checks through OR and saves less cost of a successful call. The flip side of this solution is visible on the `redeem(0)`, where the check reads cold slot. For the five methods, switching to `fused` reduces the dispatcher's code, but at the end of the chain it costs more to compare selectors. In particular, this can be seen on the `withdraw`.

## Choice of transaction history

The importer takes from [denials.json](results/denials.json) the literal data of the requests, the amounts of ETH, the expected outcomes and responses. It maintains the order and the same rotating of senders as in `auto_compare.measure`. Gas values are retrieved from Anvil receipts. `Allocation` and `Reserve` are also available for [auto.json](results/auto.json).

```sh
python3 scripts/auto_workload.py bench/results/denials.json Redemption --out .work/redeem.json
python3 scripts/hence_alpha.py build examples/auto/Redemption.hence .work/TunedBench \
  --engine auto --workload .work/redeem.json
python3 scripts/hence_alpha.py verify examples/auto/Redemption.hence .work/TunedBench \
  --engine auto --workload .work/redeem.json
```

Below are one successful creation and all 24 `Redemption` transactions, each with a weight of 1. Statistical context samples and ETH failures are not included. For each external compiler, a single image with a minimum sum on that sequence is taken. The load is used both to select our image and to measure it. The comparison describes this history without predicting new queries.

| Image | Creation | Success. | Revert | Sum |
|---|---:|---:|---:|---:|
| default | 142 746 | 224 512 | 337 551 | 704 809 |
| auto fused | 122 090 | 224 587 | 337 892 | 684 569 |
| auto fused-early | 122 522 | 224 597 | 335 788 | 682 907 |
| auto grouped-early-hot | 120 146 | 224 823 | 336 046 | 681 015 |
| auto grouped-early-hot-tail | 117 564 | 224 825 | 336 040 | 678 429 |
| auto grouped-early-hot-tail-filtered | 116 694 | 224 729 | 336 003 | 677 426 |
| auto grouped-early-hot-tail-filtered-value | 116 478 | 224 684 | 336 072 | **677 234** |
| Solar gas 1 | 124 764 | 224 783 | 335 896 | 685 443 |
| Lithe Prague | 125 548 | 224 774 | 335 767 | 686 089 |
| solc viaIR 1 | 153 864 | 225 454 | 336 751 | 716 069 |

The winner of the `grouped-early-hot-tail-filtered-value` among the 25 measured images consumes less gas per 27 575 than the standard variant. Successful calls are more expensive than standard 172 gases and cheaper than Solar on 99 and Lithe on 90. On failures, Solar wins the winner of 176 gas, Lithe wins 305. For [load](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/auto/Redemption.workload.json) with 300-fold weight of successful `redeem` from 21 image selected `fused-early-hot-tail`. In it, the frequent selector is the first. [Management](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/hence.md#selecting-bytecode-under-load) describes the weights, the exact composition of the report, and the boundary of formal verification.

### General query length checks and common recording blocks

The `grouped` mode combines minimum length checks for methods with the same number of static arguments. [Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/auto_grouped.py) compares the best option without `grouped` and shared entry blocks with the entire set of candidates, and separately saves the winners before each search extension that changed the selection. All versions run the same history, including failed transactions. Each cell on the left shows the cost before the search extension, on the right the cost after. The last three columns give the full price of the same history to external compilers. For each compiler, one image is selected for the entire history.

| History. | Creation | Success. | Revert | Sum | Solar | Lithe | solc |
|---|---:|---:|---:|---:|---:|---:|---:|
| Allocation, 18 calls | 92 296 → 92 068 | 207 847 → 207 861 | 243 644 → 243 772 | 543 787 → 543 701 | 544 968 | 548 143 | 554 595 |
| Reserve, 22 call | 76 587 → 76 371 | 214 056 → 214 136 | 306 940 → 304 933 | 597 583 → 595 440 | 620 236 | 623 378 | 633 856 |
| Redemption, 24 call | 122 522 → 116 478 | 224 597 → 224 684 | 335 788 → 336 072 | 682 907 → 677 234 | 685 443 | 686 089 | 716 069 |

At different argument lengths, the optimizer tries the `selector * (calldatasize > minimum - 1)` filter instead of going to failure. With a shortage of bytes, the selector is reset, and all subsequent checks also give zero, since the thresholds go up. Lean checks thresholds, order, full selectors, no zero selector, and bytecode comparisons down to the latter method. For ABI with `0x00000000`, this option is excluded. The filter takes 5 bytes and costs 13 gas against 7 bytes and 21 gas at the transition. A short query passes the remaining comparisons, so the cost of failure may rise.

The second filter starts with the `selector * iszero(callvalue)`. This saves one more byte of code and 5 gas on each call without ETH. For failure from the ETH you have to pay more, since the call passes the entire table of selectors. The optimizer leaves an early revert in the number of candidates and compares the full prices on receipts.

On the `Allocation`, the length filter itself costs the 90 more than the standard variant in history. Together with the ETH filter, the code is reduced from 78 to 77 bytes, the creation price is reduced by 228 gas relative to the standard version. Successful calls and failures cost 14 and 128 gas in total. The savings over history are 86 gases.

On the `Reserve` before the filter, the `grouped-preflight` won. Compared to the `grouped` at the same input, the additional upper boundary check increases runtime from 104 to 110 bytes, the creation price per 1 296 of gas, four successful `book` calls to 16 of gas each, and `full` failures to 19 of gas. But the failure of the `maxAmount` costs 21 701 instead of 23 809. This saves 729 more gas in total. The filter reduces the code to 108 bytes, deployment is cheaper on 432 gas and successful calls on 48. Failures are more expensive for 117 gas, of which five requests cost 33 gas more each. The ETH filter reduces the code to 107 bytes and the cost of creating another 216 gas. The three failures from the ETH go up for the 82 gas each. Successful calls in the end on 42 gas cheaper than Solar and 12 cheaper than Lithe.

On the `Redemption`, the `grouped-early-hot` reduces runtime from 218 to 207 bytes. The common block of record for `withdraw` and `claim`, together with the transition to it at a non-zero sum, reduces runtime to 195 bytes. Relative to `grouped-early-hot`, deployment is cheaper on 2 582 gas. Six `claim` calls pay an extra 1 per tag. Two `withdraw` calls save 2, two more 3. In total, successful calls are more expensive by 2, and failures are cheaper by 6. Two filters reduce the code by another 4 bytes to 191 bytes, the cost of creating gas on 870, successful calls on 96, failures on 37. Separately, the failure on empty data rises in price for 90 gas, for short for 25. The ETH filter reduces the code to 190 bytes and saves another 192 gas for the entire history, taking into account the 139's higher failure gas from the ETH. With a hundred times the weight of the same queries, the optimizer leaves `local-early-hot` without an additional transition.

[Report.](results/grouped.json) stores the original sequence, source and image hashes, the cost of each transaction, and the selected settings. Launch `python3 bench/auto_grouped.py --check` to play back. The script reassembles the exterior versions, checks each receipt against the original stand, and repeats the Lean check for each of the selected `auto` images along with the upper limits of the gas cost. When the images match, one run is enough.
