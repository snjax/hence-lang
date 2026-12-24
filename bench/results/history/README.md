# Comparison with Uniswap V1 Exchange and Curve 3pool

**There is no full historical protocol certificate for either of the two pools.** for both have source and reproducible local dimensions. Current [V1](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/Contracts/V1.lean), [Liquidity](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/Contracts/Liquidity.lean) and [Stable](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/Contracts/Stable.lean) describe their own transitions. Even a matching ABI does not prove equality of transitions.

| standard | Profile | Functions in profile | Function selectors | Full declarations of functions | Events | Mistakes. |
|---|---|---:|---:|---:|---:|---:|
| [ERC‑20 Reference](../../../experiment/erc20/Reference.sol) | [Token](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/FixedToken.lean) | 9 | 9 / 9 | 9 / 9 | 2 / 2 | 6 / 6 |
| [Exchange](uniswap.tsv) | V1 | 9 | 1 / 34 | 1 / 34 | 0 / 6 | — |
| [Exchange](uniswap.tsv) | Liquidity | 12 | 2 / 34 | 2 / 34 | 1 / 6 | — |
| [Exchange](uniswap.tsv) | [LP](../../../examples/historical/LiquidityToken.hence) | 9 | 9 / 34 | 9 / 34 | 2 / 6 | — |
| [Exchange](uniswap.tsv) | [ExchangeSpec](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/Exchange.hence) | 16 | 16 / 34 | 16 / 34 | 2 / 6 | — |
| Exchange | [Market](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/ExchangeActions.hence) | 34 | 34 / 34 | 34 / 34 | 6 / 6 | — |
| [StableSwap3Pool](curve.tsv) | Stable | 10 | 0 / 38 | 0 / 38 | 0 / 11 | — |
| [StableSwap3Pool](curve.tsv) | [ThreePool](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/ThreePool/Contract.lean) | 38 | 38 / 38 | 38 / 38 | 11 / 11 | — |
| [CurveTokenV2](curve_lp.tsv) | Token | 9 | 9 / 14 | 8 / 14 | 2 / 2 | — |
| [CurveTokenV2](curve_lp.tsv) | [CurveLP](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/CurveLP.hence) | 14 | 14 / 14 | 14 / 14 | 2 / 2 | — |
| Shares of Exchange, ERC–20 sample | Token | 9 | 9 / 9 | 6 / 9 | 2 / 2 | — |
| Shares of Exchange, ERC–20 sample | LP | 9 | 9 / 9 | 9 / 9 | 2 / 2 | — |

For LP, [bytecode](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/LP/Certified.lean) and [call-history](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/LP/History.lean) have been tested against the share specification. A single image starts with zero emission and has no release method. In [call-up](../v1-lp/README.md), both contracts received agreed initial balances. The old Vyper allows for the absence of the last word, while the LP rejects such requests. The ExchangeSpec string only reflects the declarations of the two DSL files and is not a certified image.

[Market](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/Exchange.md) matches all 34 named signatures and six events. ETH without data handles `receive`. Unknown selectors are deflected. [Comparison with Archival Fallback](../v1-market/README.md) highlights these differences and shows the costs of real transactions.

[Summary](coverage.tsv) compares contracts separately. 34 does not include the payable fallback exchange. 38 and 14 do not include constructors. All three entry points are placed in separate rows of detailed tables. For Exchange, `balanceOf(address)` matches in both profiles, additionally `transfer(address,uint256)` and `Transfer` event in Liquidity. In particular, the historical transfer of shares allows addresses that exclude Liquidity. A separate Token serves as a benchmark for the LP token Curve. The Stable profile does not create such a contract. The CurveLP matched the constructor. In [Lean](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/CurveLP/Source.lean), the translation of the source text is checked. The ABI comparison does not verify the execution of methods and the limitation of line length.

The historic booth addresses all 34 Exchange and Fallback features. These six histories recorded 334 direct calls. For 3pool, successful transactions cover the 23 method from 38, the rest of 15 are verified by separate reads. In the tracks of these operations, only 3 of the 14 methods are invoked by the LP contract. The pool reads the general sentence 8 times, releases LP 2 times and burns LP 3 times. Such a sample cannot be considered a check of all permissible transitions.

## Independent verification of ABI

[Supplementary summary](abi-summary.tsv) shares the match of the first four bytes of Keccak and the complete match of the declarations. [directory](abi-current.tsv) contains all the methods, events and typed errors of profiles and specifications and [Archival Standard ERC-20](../../../experiment/erc20/Reference.sol) on OpenZeppelin Contracts 5.4.0. The comparison is one-sided. The denominator of each line is determined by a standard. The number of additional elements in the profile can be checked by catalog.

The last row of the table highlights from ABI Exchange only the signatures of the nine methods and two ERC–20 events. There is no separate contract for these shares in Exchange. This line is not included in the Exchange coverage. In Exchange, `name()` and `symbol()` return `bytes32`, and Token returns `string`. `decimals()` returns `uint256` to Exchange and CurveTokenV2, `uint8` to Token.

[The discrepancy](abi-gaps.tsv) shows the reasons for pairwise comparable declarations. The line appears when the name coincides, the same selector or the presence of an editorial note about the analogue. If there is no analogue, the gap is already fixed in the full table of the corresponding standard. `wire` denotes the difference between a four-byte selector or a full topic0. Methods, errors, and events are compared in separate spaces. Internal `transition`s are checked by name in DSL and never counted as external calls.

* `Liquidity` denotes a separate pool profile for shares. `totalShares()` and `totalSupply()` have the same type of response, selectors differ. `balanceOf` in the pool refers to shares, the base token - to its own units.
* In modern pairs, `swapA` indicates the spent asset A, `buyB` indicates the purchased asset B. The historical `ethToTokenSwapInput` and `swapA` have the same type lists. In the first case, the amount of ETH is transmitted through value, two arguments mean the minimum and the term. In the second argument, the number of A and the minimum. The difference between the name and payable is visible in the table, the meaning of the numbers is checked from the source.
* Stable `reserves(address)` and `adminFees(address)` accept the address of the coin. The 3pool `balances(uint256)` and `admin_balances(uint256)` accept the index. The units of reserve measurement and the method of calculating the administrative share are also different. `exchange` does not return data, and six Stable exchange methods have results.
* In columns `fallback`, `receive` and `constructor`, the value of `reference` indicates a declaration only in the reference, a dash indicates the absence on both sides. Payable `__default__` is only recognized in the archived Exchange format. These entry points do not have a selector. DSL exports do not include constructors, so you cannot draw conclusions about the execution of the creation code. A scratch in the column of errors of the pivot table means the absence of typed errors in the ABI standard. Revert is possible.

## How to read tables

* The `line` line indicates the declaration in the local Vyper. The selector is calculated from the canonical signature. `exact_abi` requires the same name, ordered input and output types, and mutability. Parameter names and compiler gas estimation do not affect data exchange.
* [Events](events.tsv) is compared to `anonymous` and `indexed` masks from left to right. Exchange logs are the two pools in six histories. 3pool separately counts the pool logs and its LP token in 34 operations. Three coin logs are excluded.
* `analog` and `obligation` – manual comparison of the source. The `internal.` prefix stands for internal computation. For the pair, conditionally put A in place of ETH, B in place of the token being traded. A dash indicates the absence of a direct analogue or the inapplicability of the counter. The number 0 indicates the measured absence in the series.
* `matrix_hits` – Successful direct calls to Exchange from [six profiles](../../../experiment/uniswap/matrix.py), including `eth_call`, setup, and down payment. This is not the number of receipts with the measured gas. For 3pool, `tx_ok` and `tx_fail` are disassembled from [observation](../../../experiment/curve/observations.json). In `extra_calls`, the distribution of two series of quotations and the final getters bypass from [stand](../../../experiment/curve/bench.py) with a check of amounts has been reconstructed. Official state reads are not included. In `nested_lp`, direct pool calls to address LP in these 34 tracks are counted. Outside of this sample, the stand itself assigns a pool via `set_minter`.

## Sources and composition of the experiment

* [Uniswap](../../../experiment/uniswap/README.md), commit `c10c08d81d6114f694baa8bd32f555a40f6264da`. [Vyper](../../../experiment/uniswap/upstream/uniswap_exchange.vy), [ABI](../../../experiment/uniswap/upstream/uniswap_exchange.json) and [code](../../../experiment/uniswap/upstream/exchange.txt) are saved. The standard is deployed from published bytes. The historical Vyper compiler to build this Exchange is not fixed. The example does not include the implementation of the original Factory and its clone-creation process. There's only an interface and an [local registry with a test token](../../../experiment/uniswap/Fixture.sol). In the tests, there are two Exchanges, two token instances and one registry.
* [Curve](../../../experiment/curve/README.md), commit `574f44027d089de0eac765f5a74ea5ae96aba968`. [pool](../../../experiment/curve/StableSwap3Pool.vy), [ABI](../../../experiment/curve/abi.json) and [LP-token](../../../experiment/curve/CurveTokenV2.vy) are saved. Pool assembled Vyper 0.2.4 for Istanbul, made on Cancun. [ABI LP](curve_lp.abi.json) is further derived from the same source with the match check `token.init.hex`. In the stand, all three coins with the designations DAI, USDC, USDT and LP use this code with different parameters. There are no historical implementations of these three coins in this set.
* The origin of the source files is tied to SHA-256 from [Uniswap results](../../../experiment/uniswap/results.json) and [Curve build](../../../experiment/curve/build.json). Equality of bytes of a particular deployment in the main network or its state history is not established here.

## What measured

[Summary of historical options](historical.tsv) and [signature-invoice](receipts.tsv) refer to Anvil 1.8.1 Cancun. The unit is `receipt.gasUsed` with the base transaction price, calldata and applied returns. Deploy refers to a single pool, without creating dependencies and customization. For the Curve, the init size is specified before adding the constructor’s arguments, the deployment price includes the arguments.

| Option | Runtime, byte | Deploy | Success, gas. | All failure calls, gas. |
|---|---:|---:|---:|---:|
| Exchange from the archives | 12 440 | 2 734 471 | 1 618 712 | 1 618 712 |
| Archival implementation of Exchange on Yul | 3 768 | 866 497 | 1 557 554 | 1 557 554 |
| 3pool from the source | 21 199 | 4 853 946 | 2 418 528 | 2 632 674 |
| Archived 3pool with Vyper optimizations | 18 888 | 4 362 370 | 2 333 048 | 2 497 930 |

In `receipts.tsv`, these pairs form columns `original` and `rewrite`. Yul was selected on 23 successful operations. On a separate [matrix](../../../experiment/uniswap/matrix.json) 228, the measured transactions of the six histories cost 15 750 464 and 15 064 758 gas. The Curve 30 has successful and 4 rejected transactions, 144 additional quotes and 23 reads. For `exchange`, there are successful transactions in the directions 0→1, 1→0, 2→0, 1→2. There are no 0→2 and 2→1 transactions. Quotes are tested in all six. Runs check observed answers, logs, nested calls and selected state at specified inputs.

Column `strict_ir` shows the [experiment](../../../experiment/ir/README.md) with a different dispatcher and partial proof. `guard` — [3pool with additional accuracy check](../../../experiment/full/README.md). In his report, the variant is called `certified`. Proving a fragment, an arithmetic estimate, or a path from a particular point does not give a general theorem of all methods with PC 0.

[Successful calls to existing profiles](profiles.tsv) and [deployment cost](deploy.tsv) are taken from [other dimensions](../linked/README.md) to Anvil 1.4.4 Cancun after the usual CREATE. In them, V1 has 852 byte runtime and costs 237 510 gas when deployed, Liquidity - 1 512 and 380 119, Stable - 1 871 and 457 779. In Table `pool_gas` only takes into account the pool, `dependencies_gas` summarizes the creation of individual tokens. SHA-256 is taken from the linked report. It is impossible to calculate the acceleration percentage relative to historical contracts by these numbers. Different ABI, calculation and storage of reserves, the number of dependencies, their code, initial states and scenarios.

## Commitments for Exchange

| Code. | What needs to be described and proven |
|---|---|
| U1 | Single setup via `setup`, token binding and calling Factory, `bytes32` for name and symbol, `uint256` for decimals. Separately, you need the source Factory or an explicitly specified model of its behavior. |
| U2 | Deposit ETH and token and withdrawal from `deadline > timestamp`. At the start, the registry and a minimum of 10⁹ wei are checked, the share on the actual balance of ETH is issued. Then, on the sum of ETH, the whole part of the shares and tokens with unconditional +1 after dividing are calculated. Liquidity takes the number of shares and rounds up the two payments. Two lows, a pair of results, the order of transfers and the release and redemption events are needed to withdraw. |
| U3 | ETH → token. Use actual balances and subtract the `msg.value` that came in. Return the change to the buyer at the exact output before transferring the token. Verification of the exchange term allows equality. |
| U4 | Token → ETH. For both modes, consider the term, payout of ETH to `transferFrom`, the recipient, and the event. In V1 and Liquidity, both assets are ERC-20, the input is written off first, and accounting reserves are applied. |
| U5 | Token → token through `factory.getExchange`, two limits and intermediate ETH. To get the exact output, first get the quote of the second pool. You need a composition of two executions with a common revert and the order of the logs. |
| U6 | Same two-step exchange with an explicitly given address of the second pool, confirm its code or make the behavior a premise for an arbitrary address. |
| U7 | Transfer options have different buyer and recipient, address checks are distributed across wrappers and second pool, and the change and purchase event are customer-specific. |
| U8 | Four separate external quotes on the current ETH and `balanceOf`. The general formulas with 997/1000 and adding a unit at the exact output should be linked to checks of machine operations boundaries, zero arguments, and Vyper results. |
| U9 | Payable fallback calls an accurate input with a minimum of 1 and current time, returns empty data. The historical matrix verifies the empty input. For full compatibility, a separate analysis of all short and unknown requests by the actual dispatcher is required. |
| U10 | Match the share registry, `totalSupply`, all transfers including zero address, pool and transfer to yourself, and the full `Transfer` stream at issue, move and redeem. |
| U11 | For shares, add `approve`, `allowance`, `transferFrom`, and `Approval`. In Exchange, the limit is lowered for the maximum value. A direct transfer of the perpetual allowance rule from Token would change the result. |

## Commitments for 3pool

| Code. | What needs to be described and proven |
|---|---|
| C1 | Initialization of the owner, three addresses, LP, A and fees. Götter returns the original units of the coin by index. Stable uses the address and normalized reserves. |
| C2 | Change A in time, owner constraints, start time and end time, change rate, down and up interpolation and stop. Stable records A = 2000. |
| C3 | Two types of quotes and exchange on two iconic indices. Keep the order of whole divisions in `get_D` and `get_y`, to 255 iterations with a stop at a difference of ≤ 1, subtraction of the unit, different order of rounding fees. Take into account the amount received on the balance of the third coin, the permissible empty response of the token, the minimum verification, the logs and the absence of the `exchange` result. In Stable, there are six methods with sum return and integer border search. |
| C4 | `get_virtual_price`, release or incineration estimate, first and subsequent deliveries in arbitrary proportions, D count before and after fees, actual receipt and call LP. Stable only has an initial equal contribution in normalized units. |
| C5 | Proportional output, unbalanced output with a burn limit and +1, single coin output with own quote, `get_y_D`, fees, minimum checks and the corresponding order of LP calls and coins. |
| C6 | Change both fees with limits, queueing, waiting three days, application or cancellation, check all intermediate public fields, Stable's tariff and administrator share fixed. |
| C7 | Change of ownership with initiator, queue, deadline and cancellation checks, and after the transfer, you need to prove the rights of the next owner, including the link to LP metadata. |
| C8 | `admin_balances` measures the difference between the balance sheets and the balance sheets. Add the withdrawals and inclusion of surpluses into reserves. Stable maintains a separate fee counter. |
| C9 | Suspension by the owner within 60 days of creation and resumption. Reproduce the exact set of suspended actions. Proportional output is maintained. |
| L1 | Separate LP with variable offer, constructor, transfer of powers minter, release and burning only on its call and the relationship of total shares with the state of the pool. |
| L2 | Dynamic strings, decimals bitwise, and name change with authorization via `owner()` of the current minter. |
| L3 | Consider the differences between zero-address transfers, the rules for assigning a new non-zero allowance, the maximum limit and the special powers of minter at `transferFrom`. |

The example for C3 is checked in the script on the saved track. The quote for 1 000 DAI gives 999 599 501 the minimum unit of USDC. After the second reading on the same reserves, the exchange event fixes 999 599 500. The historical quote first translates the gross payout into USDC units. The exchange first subtracts the fee in normalized units. Substitution of the total result in both methods already in this example would change the observed behavior.

## Completion criterion

1. To fix the comparison boundary, including dependencies, time model, permitted addresses, gas meters and compatibility of non-standard queries. [Basic model DSL](../../../Hence/DSL/Core.lean) requires extensions for payable, call value, time, `int128`, `bytes32`, fixed arrays, and multiple results. For old behavior, you need to accurately identify decoding and errors.
2. The relationship between historical state and model. Prove it after creation and after any call, including enclosed calls, failure and insufficient gas. Compare return and error data, order of calls, logs and visible states. In case of different gas use, stipulate sufficient budgets of both parties for equality of successful outcomes and separately prove the results in case of gas shortage.
3. Link to this model specific creation/runtime of both parties or explicitly indicate that the specification is an approved translation of the source without proof of conformance to the original. Proof of execution of [V1](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/V1/Certified.lean), [Liquidity](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Liquidity/Certified.lean), [Stable](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Stable/Certified.lean) and theorems for [V1 histories](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/V1/Scope.lean), [Liquidity histories](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Liquidity/HistoryWorld.lean), [Stable histories](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Stable/Scope.lean) are available for our profiles.
4. Compare the cost after the same deployments and on the same input data in equivalent states. Display separately the gas of dependencies, creations, successful transactions and failures. Differential runs complement the check of all inputs to Lean.

## Root reproduction

For tables, Python 3.10+, installed toolchain project and local artifacts are enough.

```sh
lake build Hence.DSL.Exchange.Source Hence.DSL.Source.Json Hence.DSL.Examples.V1 Hence.DSL.Examples.Liquidity Hence.DSL.Examples.Stable Hence.DSL.Examples.Token Hence.DSL.Json Hence.EVM.Keccak
python3 bench/history.py
```

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/history.py) compares tables by byte. [Lean](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/History.lean) issues ABI valid declarations and computes Keccak. `--write` flag only recreates TSV. Transition links and commitment texts remain manually parsed source codes.

The [Independent reconciliation](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/history_abi.py) additionally requires a local Foundry `cast` (checked with 1.8.1). The script matches Keccak all signatures from the exported DSL and archival ABI with the calculation of Lean, compares the previous TSV lines, checks the ambiguity of selectors, archive hashes ERC-20 and method identifiers. For ERC-20, [MIT license](../../../experiment/erc20/vendor/OpenZeppelin/LICENSE) is saved. The `--replay-erc20` option also reassembles the benchmark with local solc 0.8.34 and compares ABI, selectors, build parameters, creation and runtime. The checks work without an external RPC.

```sh
python3 bench/history_abi.py --replay-erc20
python3 bench/test_history_abi.py
```

Without solc, use `python3 bench/history_abi.py`. Its `--write` updates only three `abi-*.tsv` files. [Tests.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/test_history_abi.py) changes inputs to memory and checks that a change in result type, mutability, indexed, anonymous, typed error, selector conflict, and fallback-receive mixing are detected. The reconciliation describes the interfaces. It does not establish the matching of transitions or decoding of arbitrary calldata.

To repeat historical measurements, Anvil 1.8.1 in PATH, solc 0.8.34 and Python 3.8.20 environment with [dependencies Vyper](../../../experiment/curve/requirements.txt) are required.The path to solc is the default `~/.svm/0.8.34/solc-0.8.34`, it can be changed via `SOLC`.

```sh
python3 bench/history.py --replay /path/to/vyper-0.2.4/bin/python
```

This command runs archive stands on the local network, compares results with saved files, and does not install packages. For individual measurements of modern profiles, use [linked instructions](../linked/README.md). Checking the tables does not trigger the re-verification of proof.
