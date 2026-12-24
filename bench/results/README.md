# Measurements on Cancun

> **All pages of this folder are a record of the compilers before [Core](../../design/Core.md).** These are no longer in this repository. The programs and sources that this page names are those of [0.1.0-alpha.3](https://github.com/snjax/hence-lang/tree/v0.1.0-alpha.3). The present comparison is in the [gas guide](../../docs/gas.md).

In the archived Anvil runs, the candidate used less gas than all 17 settings of solc, Solar and Lithe for each of eleven deployments and 169 successful calls. These include 44 arithmetic calls, 42 DSL formula calls, 40 token calls, ten V1 calls, 13 Stable calls and 20 Liquidity calls. The smallest margin was one gas unit on Liquidity's `name()` and `reservesB()`. For alpha.3, see the [gas guide](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/gas.md) for the workloads, versions and individual losses.

| Table | Contents |
| --- | --- |
| [summary.tsv](summary.tsv) | Dimensions in bytes, gas creation, amounts of gas, number of wins and matches on individual transactions |
| [calls.tsv](calls.tsv) | All token and pool calls, DSL boundary examples, and the first input of the remaining groups of pure functions |
| [tools.tsv](tools.tsv) | Versions and SHA-256 binary files on Linux x86-64 |
| [images.tsv](images.tsv) | SHA-256 create and runtime codes for each profile, separately historical V1 |
| [historical.tsv](historical.tsv) | Context for the ETH/ERC–20 V1 exchanger with another ABI and local registry |

[Separate experiment with DistinctMarket](distinct_compilers/README.md) compares the creation of an exchange to address verification, four successful exchanges, and six rejected calls, which are not in the table above.

[QuotedMarket](quoted_compilers/README.md) combines quotes and exchanges. On a separate history, Fixed saves 10 677 gas on creation and 1 167 gas on 19 calls compared to Solar. Calling an unknown selector costs 89 more gas.

[LiquidityMarket](liquidity_compilers/README.md) adds share transactions to quotes and exchanges. In a two-supplier scenario, Fixed saves 5 376 gas on deployment and 3 918 on 31 call compared to Solar `v24`. Compared to the Solar `v29`, both successful exchanges from the Fixed are cheaper to the 12 gas each. With two rejected exchanges, `v29` wins 42 gas on four tries and 109 on four reads.

[PoolShares](pool_shares_compilers/README.md) holds the shares of both suppliers in the pool itself. On deployment and 34 calls, Fixed saves 8 038 gas relative to Solar, 123 603 relative to solc and 179 059 relative to Lithe. Building the Solar `v61` with the minimum sum per call wins 122 gas on four exchange attempts and 126 on seven reads. For Solidity, both `mapping` and direct share addressing have been tested.

[SharePool](share_pool_compilers/README.md) allows direct transfers of shares and debits upon authorization. With the same static call behavior, Fixed saves 15 660 gas on deployment and 57 calls relative to Solar, 166 894 relative to solc and 194 888 relative to Lithe. On some calls, the Fixed is cheaper than the best Solar build on this indicator on the 5 756 gas. A separate series shows the price of early failure in a static call.

[SharePool and two Token](project_pool/README.md) compares three Fixed project profiles and nine pairs of reference builds on a single history. All three constructors and 63 call are included. PoolLeanOps saves 32 180 gas relative to the best Solar pair by sum, second to it in 19 transactions.

[RemoteQuotes](remote_quotes/README.md) separately compares the two quotes to the external balance reading, with Fixed having the minimum deployment price and Solar having the minimum call price.

[ReserveQuotes](reserve_quotes/README.md) asks for both reserves from tokens. Fixed deploys less than Solar's closest result on 4 344 gas, six calls total less than 309. Both groups of quotations are measured separately from the base 169 transactions.

## Checking without a network

Follow the [historical checkout and build procedure](../README.md#reproduce-the-historical-inputs) before running `python3 -B bench/report.py --offline`. It compares the saved results with the generated files without contacting a node. Only the original research archive with `artifacts/manifest.json` supports `--artifacts artifacts`. The alpha.3 release ships Claim and Count as its reference packages.

[Verification](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/audit.py) compares the sizes and SHA-256 bytes, the cost of deploying all eleven programs with Lean statements, and for seven pure methods, the price of each call with calldata. [Generator](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/report.py) checks the set of versions and 17 settings, hashes of source files and recalculates all tables from [measurement](measurements.json). Such a reconciliation reveals a mismatch of files. The proof is checked by Lean and repeated measurements are performed separately.

## Reading tables

* In `summary`, column `n` shows the number of dimensions per row. `wins` and `ties` count for each input compared to the best of the 17 settings. The `creation_bytes` and `runtime_bytes` lines compare lengths in bytes. All other values are expressed in the full `gasUsed` receipt, including the base transaction value and calldata. `deploy_with_value` means failure when created with 1 wei.
* Columns `solc`, `solar`, and `lithe` have minimums for the compiler. For a group of transactions, the cost of each setup is first summed up across the entire group. The lowest of these amounts is selected. Therefore, summing up the individual cells of `calls` can give a different result. In `calls`, negative `candidate_minus_best` means savings.
* `previous` shows the recovered previous code from [variants.py](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/variants.py). `experiment` shows the original token from [experiment](../../experiment/token/README.md). These columns and the historical ETH/ERC‐20 are not involved in the winning count. The dash indicates no measurement.
* Reverts are accounted for separately. According to them, V1 and Stable are cheaper than all settings in 11 from 11 and 13 from 13 cases. The ERC-20 is cheaper in the 29 from the 47. Liquidity wins 26 out of 27, a failure on an incorrect `transfer.dirty` address is more expensive on 118 gas. All seven pure methods yield on ETH calls, truncated requests, and unknown selectors. Case identifiers and formulas are counted from scratch within each group in the order of [cases](../run.py) and [FORMULAS](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/hence.py).

## Restrictions

The V1 and Stable profiles capture a set of ERC–20 with 10²⁴ and one liquidity provider. Addresses from DSL are used for operations. In the V1 tests, the initial deposit, fixed entry and exit trades and reads are checked. Stable checks the initial deposit, six fixed-entry exchange directions, reads, and three major exchanges. A separate Liquidity profile adds to V1 the second supplier, replenishment, withdrawal up to the last share and transfer of shares. The historical Curve costs were not measured in these tables.

All implementations of one profile pass through a common scenario. All three pools use the same token version. The solc and Solar compilers target Cancun, Lithe target Prague. Each result is obtained on Anvil in Cancun mode. Compatibility of the later goal is tested for the completed paths. The Solar code generation is experimental. Measurements do not guarantee advantages for arbitrary sequences of operations and new versions of compilers. Lean's proof of bytecode and its behavior is verified by [separately](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/check.py).

## Reproduction

To measure the archived profiles again, run these commands at the [historical revision](../README.md#reproduce-the-historical-inputs) on Linux x86-64.

```sh
python3 bench/toolchain.py
lake build Hence.IR Hence.Examples.Binary Hence.Flash.GrantCode
lake env lean --run scripts/Emit.lean
python3 bench/run.py --operation all --require-win --output .work/arithmetic.json
python3 bench/hence.py
python3 bench/erc20.py --output .work/token.original.json
python3 bench/variants.py --output .work/variants.json
python3 bench/liquidity.py --output .work/liquidity.gas.json
python3 bench/report.py
```

The last command checks the versions, the exact set of settings, the hashes of the source bytes and all the tables. The `--write` flag replaces the tables with the results of the local run.
