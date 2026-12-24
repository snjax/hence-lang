# Complete search of market and token settings

For [one Cancun history](../history.jsonl), **all 1 653 unique pairs of images** is checked from a grid of external compilers. The best pair in terms of total value Solar remained the same. When choosing only the cost of 59 calls, there was an Solar variant on 2 204 gas cheaper than the previous minimum and an solc variant on 5 629 gas cheaper. In [first-hand](../README.md), for these purposes, settings were selected for individual market and token histories.

## Gas for full history

Each row corresponds to one assembly over all 63 transactions, and for each external compiler, the pair with the minimum amount is shown.

| Assembly | Market and token code | Four deployments | 59 calls | Totally. |
|---|---|---:|---:|---:|
| Market | basic | 1 002 603 | 2 847 803 | 3 850 406 |
| MarketProfiled | token | 945 651 | 2 838 265 | 3 783 916 |
| MarketCompact | compact | 919 515 | 2 838 568 | 3 758 083 |
| Solar | m14-t07 | 923 658 | 2 845 726 | 3 769 384 |
| Lithe | m01-t01 | 1 144 345 | 2 867 241 | 4 011 586 |
| solc | m24-t41 | 1 205 113 | 2 876 498 | 4 081 611 |

For Solar, the minimum amount is given by the `size/1/slots` market and the `gas/1/tag` token. The cheapest calls are given by another pair of `m08-t13` with `gas/10000/slots` and `gas/10000/tag`. It spends 2 841 129 gas on calls and 955 660 on deployment. For solc, the minimum on calls is 2 869 059 gas with a pair of `m29-t53`. The Lithe has one pair of lows. All four points on the common Pareto boundary belong to Solar. The combination of different compilers did not improve any minimum.

MarketCompact saves 11 301 gas (0.30%) by the amount of the best external pair. The MarketProfiled saves 2 864 gas on calls relative to the best external pair for calls. [Separate measurement MarketShared](../shared/README.md) on the same history gave 915 405 gas for deployment and 2 838 775 for calls. Its 3 754 180 sum is lower than the best external result per 15 204 gas (0.40%). MarketShared was not measured again in this run.

## Coverage

| Compiler | Market, settings | Market, images. | Token, settings. | Token, images. | Steam by one compiler |
|---|---:|---:|---:|---:|---:|
| solc | 24 | 15 | 48 | 35 | 525 |
| Solar | 24 | 12 | 48 | 20 | 240 |
| Lithe | 2 | 2 | 2 | 2 | 4 |
| Totally. | 50 | 29 | 98 | 57 | 769 |

All settings are taken from measurements [market](../../liquidity_compilers/settings.tsv) and [token](../../token_compilers/strict/settings.tsv). Solc tested `viaIR` and `legacy`, Solar `gas` and `size`. The `runs` parameter has four values of the predicted number of executions - 1, 200, 10 000 and 1 000 000. For Lithe, the target version of Prague is used. For each mode, there are three versions of Solidity for the market and six for the token, two versions of Lithe per contract. All tokens use [STATICCALL strict semantics](../../token_compilers/README.md#static-calls).

Of the 4 900 setup combinations, only variants with the same **and** bytes of each contract execution are combined. In addition to the 769 pairs of a single compiler, all 884 mixed pairs have been tested. In each run, all three tokens use the same image with different addresses and states.

* [All sums](settings.tsv) specifies one image setting. [Entry points](inputs.json) contains all equivalent settings, versions, source hashes, and bytecode.
* [Pareto border](frontier.tsv) shows pairs for which there is no cheaper option for one indicator at the same or less cost of another. Indicators are deployment and calls. The `all` group includes all external pairs. In the other groups, the market compiler is listed first.
* [Gas on receipts](receipts.tsv) is given in the order of [baseline](../history.jsonl) transactions. For three projects and eight pairs from the old sample, the cost coincided on each transaction.

## Restrictions

The 1 653 external pairs accounted for 104 139 transactions and 1 682 754 control reads. In each run, [same-scene](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/project_market.py) on a separate chain, Anvil checks arguments, answers, bounces, logs, child calls, and 1 018 state reads. Gas is only taken from top-level receipts. Enclosed calls have already been paid, and additional state requests are not included in the amount. The comparison covers specific settings and source codes. Other versions of tools, contract forms, and loads can change the outcome. The MarketCompact and MarketShared were chosen with this in mind. The match of observations on it does not prove the equivalence of arbitrary calls.

## Repeat

From the root of the repository, prepare three [instruction](../README.md#reproduction) packages to recompile the benchmarks, run the entire matrix, and byte-byte check the four results files.

```sh
python3 -B bench/project_market_frontier.py .work/Market .work/MarketProfiled .work/MarketCompact --jobs 4 --check
```

The `--jobs` parameter limits the number of parallel Anvil processes. To update the results, replace `--check` with `--write`. The script checks the metadata of finished projects. Use `scripts/hence_alpha.py verify` to re-check the proof, as in the first comparison.
