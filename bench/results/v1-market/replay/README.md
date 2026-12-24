# Replay of ETH transfers and nested calls on two V1 exchanges

The [Market](history.jsonl) and [historical V1](v1/history.jsonl) traces each contain 173 mined transactions on a fresh Anvil 1.4.4 chain with Cancun rules. The [workload](../README.md) exercises all 34 named exchange methods, the empty payable fallback and all six event types. It uses the same two ERC-20s and a fixed two-entry registry in both runs. The registry forwards setup and resolves exchanges. Factory administration and creation are outside this workload.

## Gas on matching outcomes

| Receipts | Count | Market | V1 | Market − V1 |
|---|---:|---:|---:|---:|
| Deploy two tokens, two exchanges and registry | 5 | 2,038,253 | 6,021,779 | −3,983,526 |
| Token transfers and approvals for funding | 6 | 285,676 | 285,676 | 0 |
| Setup, exchange operations and ABI checks | 161 | 5,817,401 | 6,207,099 | −389,698 |
| **Total** | **172** | **8,141,330** | **12,514,554** | **−4,373,224** |

The [operation table](operations.tsv) splits successes and reverts. The three gas columns are totals. The last two are the smallest and largest individual differences. Two failed `addLiquidity` transactions (42 and 43) cost 2,158 more gas each under Market. The [Market](gas.tsv) and [V1](v1/gas.tsv) tables give receipt costs including intrinsic gas and refunds. Children are already included in these costs. The 167 post-deployment transactions cost 6.00% less in total on Market, including 85 reverts. This percentage depends on call mix and frequency.

Transaction 173 passes only the `balanceOf` selector. Market reverts and V1 reads the zero address, returning one LP unit. Both raw traces retain the observation. The comparison above excludes it. Three other [decoder differences](../differences.tsv) run in disposable snapshots and leave no blocks on the exported chain. The [133 additional probes](../abi.tsv) use simulated calls.

## Format and scope

The manifests for [Market](inputs.json) and [V1](v1/inputs.json) contain repository-relative paths and SHA-256 digests of the decoded images. Deployment order is `tokenA`, `tokenB`, `poolA`, `poolB`, `registry` with image indices `[1, 1, 0, 0, 2]`. For CREATE the [exporter](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/anvil_history.py) checks the initcode prefix and the returned runtime, then records only constructor arguments and the marker `runtime`. The role identifies the registry even though its deployment shares the `deployToken` group with the other support contracts.

Each block contains one transaction. Timestamps start at 2,100,000,000 and advance by ten seconds. The manifests give the initial ETH balances. Each row records the post-transaction balances of all three users and five contracts in wei, the effective gas price and transaction gas limit. The comparison adds back cumulative fees for each sender only when comparing balances across runs. The JSON preserves actual balances.

Each trace includes 190 nested calls up to two levels deep. Every child has its own gas budget, gas consumed and ordered children. The TSV counts all descendants. Even reverted parents retain their child traces. For example, in transaction 165 the exchange sends ETH successfully before the token rejects a debit. The parent reverts and the receipt has no logs. The runner compares call trees, values, output bytes, errors, logs and fee-adjusted balances. Gas budgets of children can differ across implementations. Agreement on this finite workload gives no universal equivalence guarantee.

## Reproduce

Run from the repository root on Linux x86-64.

```sh
python3 -B bench/toolchain.py
python3 -B bench/v1_market_history.py --check
```

The [runner](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/v1_market_history.py) checks both executions against the [pinned observations](../record.json) and [per-transaction costs](../gas.tsv). It requires a byte-for-byte match of the exported files. Use `--write` to regenerate them.

## Lean replay

With a clean output directory, build the package once and replay both histories.

```sh
python3 -B scripts/verify_market.py examples/historical .work/Market --export
python3 -B scripts/verify_market_history.py examples/historical .work/Market \
  bench/results/v1-market/replay .work/MarketTrace.lean --compare
```

The certificate checks the linked deployment, both executions and the comparison up to the first observable difference. Each execution continues through transaction 173. The trust report records native computation. The historical code is supplied independently of the paths in the receipt manifests.

For the candidate, `ServiceTrace.firstDivergence` checks the entered calls to
both pools against `DSL.Exchange.Full.program`, including nested calls, exit
data and committed events. After each transaction it compares the pool fields,
LP balances and allowances for all 64 ordered pairs of the eight participants,
plus additional keys written by the model. This claim concerns the supplied
history. It does not quantify over other callers or other transactions.

`FrameReplay.run_result` equates the projection of the journal tree with
`World.Execution.run`. The checker compares the depth of every entered call,
checks successful pool frames even under a reverting parent, and requires
the closed gate's exact refusal for a recursive entry, including STATICCALL.
This replay mode rejects DELEGATECALL and does not admit flash callbacks.
