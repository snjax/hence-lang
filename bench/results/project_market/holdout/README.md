# Testing MarketGuided on a different load

MarketGuided uses an [The first 63 transactions](../history.jsonl) profile. [A new history of 117 transactions](history.jsonl) saves **11 040** bytes relative to MarketShared. Both builds spend the same amount on deployment. 113 calls MarketGuided is cheaper than 111, more expensive than two reads `allowance` to 66 gas each.

| Assembly | Four deployments | 113 calls | Totally. |
|---|---:|---:|---:|
| MarketShared | 915 405 | 5 402 462 | 6 317 867 |
| MarketGuided | 915 405 | 5 391 422 | 6 306 827 |
| Solar m14-t07 | 923 658 | 5 416 829 | 6 340 487 |
| Solar m14-t19 | 930 810 | 5 412 696 | 6 343 506 |
| Solar m14-t13 | 939 882 | 5 401 823 | 6 341 705 |
| Solar m08-t13 | 955 660 | 5 395 088 | 6 350 748 |
| solc m24-t41 | 1 205 113 | 5 492 221 | 6 697 334 |
| solc m29-t53 | 1 549 830 | 5 471 677 | 7 021 507 |
| Lithe m01-t01 | 1 144 345 | 5 486 162 | 6 630 507 |

The gap MarketGuided from the best external result was 33 660 gas (0.53%) by sum and 3 666 gas (0.068%) by call. Solar m08-t13 all 60 quotes cost 6 090 gas cheaper, and direct calls tokens on 534 cheaper. The cost of the methods can be compared with [receipts](gas.tsv).

| Operations | MarketShared | MarketGuided | Solar m08-t13 |
|---|---:|---:|---:|
| 60 quotations | 2 150 028 | 2 148 708 | 2 142 618 |
| 32 Attempts to Exchange | 1 984 815 | 1 976 829 | 1 983 029 |
| Liquidity initialization and two replenishments | 355 337 | 354 721 | 356 809 |
| Four withdrawals | 310 476 | 309 556 | 311 558 |
| 14 Direct Token Calls | 601 806 | 601 608 | 601 074 |

## Comparison conditions

The [seven-fold](settings.tsv) selection is based on the [first](../frontier/README.md). Included are four Solar pairs on the common Pareto boundary and sum and call minima for solc and Lithe. The Lithe has one pair. Before repeating, [hashes](inputs.json) images of the creation and execution of all nine builds on [baseline](../guided/inputs.json) and [compiler](../frontier/inputs.json) are checked. At the new load, a full search of settings was not carried out.

Two participants request both quotes before each exchange. 12 sales of X and 18 sales of Y. Two inflated lows result in a revert after an input debit. Between exchanges, a third-party authorisation shall replenish the X reserve. At the end, both participants take the remaining liquidity.

For each build on a separate Anvil Cancun chain, four CREATE addresses, five [permit-key](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/LiquidityInterleave.scope.json) addresses, answers, reverts, 93 events, 230 child STATICCALL, 83 child CALL and 2 499 state control reads are checked. Gas is recorded on top-level receipts. Quotes are sent as paid transactions. Test reads via `eth_call` are not included in the flow rate. It's the final test. For another mix of transactions and free quotes, the cost ratio may change.

## Repeat

From the root of the repository on Linux x86-64

```sh
python3 -B bench/toolchain.py
for name in MarketShared MarketGuided
do
    python3 -B scripts/hence_alpha.py build "examples/fixed/$name.json" ".work/$name" --engine project --trust native
done
python3 -B bench/project_market_holdout.py .work/MarketShared .work/MarketGuided --check
```

If you already have packages and tools, the last command is enough. It cross-checks metadata, repeats history, and compares four bytes of results. To re-check the proof Lean, use `hence.py verify` instead of `build` in the same cycle.
