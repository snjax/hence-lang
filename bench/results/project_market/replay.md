# Comparison of gas in Lean

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/project_market_replay.py) compiles LiquidityMarket and Token pairs from [source-book](../../fixed_profile/) for solc, Solar and Lithe. It compares tool versions, hashes, sizes and SHA-256 bytecode creation and execution with published measurements. For Fixed, it reads only bytecode of two project images and also checks sizes and hashes. The certificates of the packages themselves are verified by `hence verify`.

For each history, the script constructs one `Hence.Request.delivered` theorem. Within the theorem, all builds have a single list of transactions, including gas limits, call results, events, and nested calls. The parameters are the two images returned by the constructors and the list of `gasUsed` values. The first image relates to the market, the second is used for three tokens.

* [ProjectReplay](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/ProjectReplay.lean) checks the token addresses in the constructor and executes the history from an empty state. It checks each return or revert, logs, subsidiaries and the cost of each transaction, taking into account the return of gas. The price of the enclosed calls is already included in the parent receipt.
* [ModelReplay](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/ModelReplay.lean) additionally executes [DSL market](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/LiquidityMarket.lean), including four market state fields after each transaction since its inception.
* Lean sums up deployments, calls, and total expense, then reconciles those amounts and differences with the expected table. `baseMinus…` columns contain **first line minus current line** within a single history. Negative value means the advantage of the first assembly.

The comparison is limited to [63 transactions](history.jsonl) with 112 child calls and [117 transactions](holdout/history.jsonl) with 313 child calls. In the first history we take [eight-two](settings.tsv), in the second [seven](holdout/settings.tsv). Both histories start anew. Separate `eth_call` test reads remained in booth Anvil. Verification covers bytecode tokens on these histories. The equivalence of their DSL tokens on arbitrary data requires separate proof. Accepted correct transaction shells, specified addresses, empty access lists and the recipient of the fee outside the project. ETH transmission, signature verification and nonce address calculation are not available here.

## Repeat

From the root of the repository after installing dependencies

```sh
python3 -B bench/toolchain.py
for name in MarketAuto MarketGuided
do
    python3 -B scripts/hence_alpha.py build "examples/fixed/$name.json" ".work/$name" --engine project --trust native
done
d=bench/results/project_market
python3 -B bench/project_market_replay.py --output .work/market-comparison --jobs 2 \
  --candidate MarketAuto .work/MarketAuto "$d/auto" "$d/holdout/auto" \
  --guided .work/MarketGuided
```

For comparison, only external builds can be removed `--candidate` and `--guided`. The `--tool solar` and `--history market` options reduce the set of checks. For each launch, you need a free exit path. The script saves `market.lean` and `holdout.lean` files with full bytes and receipts. Next to each, an `.lean.trust.json` report appears with a hash of text and a list of axioms used. Verification uses `native_decide` and trusts native Lean computations.

To re-check the received text can be performed

```sh
lake env lean --trust=0 .work/market-comparison/market.lean
lake env lean --trust=0 .work/market-comparison/holdout.lean
```
