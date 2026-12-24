# Limiting the cost of choosing a method

[MarketMinimax](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketMinimax.json) and [PoolMinimax](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/PoolMinimax.json) define `"optimization": "auto-minimax"`. For the client, the compiler first minimizes the most expensive path of the dispatcher among the available layouts, then compares the deployment and calls according to the usual forecast. When manually selecting settings, the same criterion includes `minimaxDispatch: true` in the `client` or `providers` profile. In automatic mode for tokens, the former [auto](../auto/README.md) operates. Their bytes and frequencies remained the same.

The evaluation includes the path from selector extraction to entry into the method or to total failure. The lock check, ABI check and the body itself are counted separately in the transaction expense. All possible selectors, including unknowns, are considered. In both projects, the `selector & 31` index was chosen. All indexes used are different, in each transition there is a check of the full selector. The longest path was shortened from 187 gas at Market and 297 at Pool to 68 in both cases. A well-known selector stands for 57, unknown in the occupied 68 cell, in the empty 34. If the table does not fit into single-byte addresses, the compiler can also select scaled addresses. In small ABI, a linear chain is possible.

## Measurements on Cancun

| History. | Transactions | Embedded calls | Deployment | Calls | Totally. | Change in amount to auto |
|---|---:|---:|---:|---:|---:|---:|
| [Market](gas.tsv) | 63 | 112 | 920 153 | 2 831 777 | 3 751 930 | +16 775 |
| [Market, other sequence](../holdout/minimax/gas.tsv) | 117 | 313 | 920 153 | 5 380 627 | 6 300 780 | +10 692 |
| [Pool](../../project_pool/minimax/gas.tsv) | 66 | 67 | 796 657 | 2 690 436 | 3 487 093 | +19 534 |

Executable code Market has grown from 930 to 1 013 bytes. Calls in the two series fell in price on the 1 159 and 7 242 gas, the deployment rose in price on the 17 934. In Pool, the size grew from 1 337 to 1 441 bytes, calls fell in price on 2 961, deployment went up in price on 22 495. On all three short histories, the `auto` is cheaper in value. For example, all other things being equal, the difference in the Market deployment price will pay off after 209 quotations `quoteX` with saving 86 gas per call or after 167 `quoteY` calls with saving 108. The frequent failure of the `removeLiquidity` in the first series has risen in price on the 24.

In [first-line](../settings.tsv), the minimum call expense among the measured Solar pairs was 2 843 333, in Lithe 2 867 241. In [second](../holdout/settings.tsv), Solar had a minimum call rate of 5 395 088 (m08-t13), by the sum of 6 340 487 (m14-t07). Lithe (m01-t01) respectively 5 486 162 and 6 630 507.

In the [linearly](../holdout/gas.tsv) with the Solar m08-t13 build, the new mode wins in the 104 from 117 receipts, including deployments. The `auto` had an 44 win. All 30 `quoteX` and 30 `quoteY` calls became cheaper than Solar on 14 and 47 gas, respectively. There are losses on direct calls of the token `approve` (8 × 65), `transfer` (3 × 14) and `allowance` (2 × 52). Lithe won 109 out of 117 receipts, lost 8 direct `approve` calls over 21 gas. The second series uses the same bytes as the first. The forecast is based on the first history, but the results of the second one were already known in the development of optimization. Another independent history will be needed to assess the new data.

## Verification

From the root of the [tool-bound](../README.md) project, you can reassemble Lean certificates and repeat measurements on Anvil.

```sh
for name in MarketMinimax PoolMinimax; do
  python3 -B scripts/hence_alpha.py build examples/fixed/$name.json .work/$name --engine project --trust native
  python3 -B bench/project_auto.py $name .work/$name --check
done
```

Each project’s certificate verifies real bytes and attached histories. For arbitrary series, prerequisites from `Linked.lean` apply, including splitting the keys of paired tables and covering accesses to them. The exact gas figures refer only to the transactions attached. The choice of the optimal layout remains the heuristic of the compiler.

To test both Market series, along with published pairs solc, Solar and Lithe, `bench/project_market_replay.py` from commit `188aa104` is used in one theorem for each history. The script reassembles the benchmarks and compares the costs of each transaction with the execution in Lean.

```sh
python3 -B bench/project_market_replay.py --output .work/minimax-proof \
  --candidate MarketMinimax .work/MarketMinimax \
  bench/results/project_market/minimax bench/results/project_market/holdout/minimax --jobs 2
```
