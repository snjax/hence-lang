# Gas benchmarks

Deploying a pool and two tokens, then sending 62 transactions, cost 3,929,322 gas with Hence. The closest build was Solar at 3,962,461. For the [alpha token](#token-transfers), Solar cost 50,572 gas less than Hence. The [beta token](#tokenhence-on-cancun) saved 10,863 gas against Solar on the same workload.

## Pool and two tokens

Each column uses **one build for the entire workload**. Bold marks the lowest gas in a row. The individual transactions are examples from the run. The totals include all three deployments and all 62 calls, including five reverts.

<!-- pool -->
| Transaction | Hence | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| Deploy X | **192,856** | 252,006 | 193,253 | 202,720 |
| Deploy Y | **192,856** | 252,006 | 193,253 | 202,720 |
| Deploy pool | **382,934** | 546,298 | 403,999 | 571,635 |
| Approve X | 46,097 | 46,144 | **46,021** | 46,076 |
| Transfer X | **50,825** | 51,111 | 50,867 | 50,911 |
| Add liquidity | **94,414** | 96,319 | 95,175 | 95,979 |
| Quote X | **35,847** | 36,360 | 35,966 | 36,491 |
| Swap X · revert | **52,033** | 53,173 | 52,297 | 52,977 |
| Swap X | **62,531** | 63,992 | 62,879 | 63,681 |
| Remove liquidity | **66,958** | 68,597 | 67,553 | 68,206 |
| Token calls (12) | 563,448 | 565,329 | **563,181** | 563,823 |
| Pool calls (50) | **2,597,228** | 2,641,522 | 2,608,775 | 2,634,903 |
| Deploy | **768,646** | 1,050,310 | 790,505 | 977,075 |
| 62 calls | **3,160,676** | 3,206,851 | 3,171,956 | 3,198,726 |
| Total | **3,929,322** | 4,257,161 | 3,962,461 | 4,175,801 |
<!-- end -->

Of the 327,839 gas saved over solc, **281,664 came from deployment**. Across all 62 calls the difference was 46,175 gas, or 1.4%. Against Solar, the savings were 21,859 on deployment and 11,280 across calls.

The pool starts with 403,007 X and 97,019 Y. In transaction 14, the second token rejects a liquidity deposit. After the user changes the allowance, transaction 16 succeeds. Transaction 32 reverts because the output would round to zero. The table uses transaction 34 for the successful X swap.

[All 65 receipts](../bench/results/project_pool/holdout/gas.tsv) · [Inputs, outputs and logs](../bench/results/project_pool/holdout/history.jsonl) · [Compiler options](../bench/results/project_pool/holdout/settings.tsv)

## Token transfers

The same transfer costs more when the recipient starts with a zero balance. The cost also depends on how a contract handles self-transfers, zero amounts and unlimited allowances. In this run, a zero-value transfer cost 4,616 gas more with Hence than with Lithe.

<!-- token -->
| Transaction | Hence | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| Deploy | 202,374 | 274,314 | **200,221** | 208,818 |
| `balance.initial` | 23,780 | 23,880 | **23,721** | 23,789 |
| `transfer.new` | 50,946 | 51,273 | **50,885** | 50,932 |
| `transfer.existing` | 33,846 | 34,173 | **33,785** | 33,832 |
| `transfer.zero` | 28,222 | 23,880 | 23,672 | **23,606** |
| `transfer.self` | 26,246 | 26,166 | 25,868 | **25,860** |
| `transfer.insufficient` · revert | 24,190 | 24,281 | **24,097** | 24,105 |
| `approve.finite` | 45,847 | 45,772 | **45,649** | 45,704 |
| `approve.change` | 28,747 | 28,672 | **28,549** | 28,604 |
| `transferFrom.partial` | 56,535 | 56,950 | **56,451** | 56,542 |
| `transferFrom.infinite` | 36,635 | 36,854 | **36,393** | 36,541 |
| 47 calls | 1,467,465 | 1,430,509 | **1,419,046** | 1,420,916 |
| Total | 1,669,839 | 1,704,823 | **1,619,267** | 1,629,734 |
<!-- end -->

The [token](../examples/fixed/Token.lean) has a fixed supply, six methods and two events. These numbers include transaction overhead. A read such as `balance.initial` was sent as a transaction to measure gas. An off-chain `eth_call` has no transaction fee.

### Token.hence on Cancun

The beta [source book](../examples/fixed/Token.hence) has the same six methods. The default compiler uses [cold storage estimates](fixed.md#optimizing-for-a-workload) to choose a shortcut for zero transfers while preserving the event. It receives neither history. The strict history includes seven zero transfers. The positive history changes each of these amounts to one.

<!-- book -->
| Gas | Default | `--expected-calls 0` | Best Solar |
|---|---:|---:|---:|
| Deploy | 192,254 | **190,526** | 193,301 |
| Strict, 47 calls | **1,416,150** | 1,458,263 | 1,418,290 |
| Strict, deploy and call | **1,608,404** | 1,648,789 | 1,619,267 |
| Positive, 47 calls | **1,474,583** | 1,475,723 | 1,475,808 |
| Positive, deploy and call | 1,666,837 | **1,666,249** | 1,670,892 |
<!-- end -->

The default runtime is 435 bytes. It saves 10,863 gas against Solar on the strict total and 4,055 on the positive total. Pricing deployment alone produces a 427-byte runtime. On the positive history this saves 1,728 gas at deployment and costs 1,140 more across the calls.

Passing the strict history at build time reproduced the default bytes. Passing the positive history reproduced the smaller image. Verification uses the source and package alone. Each Solar row reports its own minimum over the pinned settings, with one image per total. See the [receipts, assumptions and reproduction commands](../bench/results/token_compilers/book/README.md) for the comparison with solc, Solar and Lithe.

## Eight workloads

In the alpha comparison, Hence has the lowest combined cost in seven workloads. All seven are related AMM examples. Solar wins the standalone token workload. Compare columns within a row. Only the last workload includes deployment of both external tokens.

- [MeasuredMarket](../examples/fixed/MeasuredMarket.lean) prices a swap from the tokens actually received. [DistinctMarket](../examples/fixed/DistinctMarket.lean) also rejects identical token addresses at deployment. [QuotedMarket](../examples/fixed/QuotedMarket.lean) exposes quotes in both directions.
- [LiquidityMarket](../examples/fixed/LiquidityMarket.lean) uses a separate share token. [PoolShares](../examples/fixed/PoolShares.lean) tracks LP balances internally. [SharePool](../examples/fixed/SharePool.lean) adds transferable shares and allowances.

<!-- matrix -->
| Workload | Hence | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| Token · Deploy | 202,374 | 274,314 | **200,221** | 208,818 |
| Token · 47 calls | 1,467,465 | 1,430,509 | **1,419,046** | 1,420,916 |
| Token · Total | 1,669,839 | 1,704,823 | **1,619,267** | 1,629,734 |
| MeasuredMarket · Deploy | **171,713** | 211,167 | 185,518 | 250,173 |
| MeasuredMarket · 10 calls | **473,101** | 476,893 | 473,219 | 477,285 |
| MeasuredMarket · Total | **644,814** | 688,060 | 658,737 | 727,458 |
| DistinctMarket · Deploy | **171,933** | 211,421 | 185,636 | 250,355 |
| DistinctMarket · 10 calls | **473,101** | 476,893 | 473,219 | 477,285 |
| DistinctMarket · Total | **645,034** | 688,314 | 658,855 | 727,640 |
| QuotedMarket · Deploy | **195,275** | 246,406 | 205,952 | 294,690 |
| QuotedMarket · 19 calls | **787,639** | 795,480 | 788,806 | 800,528 |
| QuotedMarket · Total | **982,914** | 1,041,886 | 994,758 | 1,095,218 |
| LiquidityMarket · Deploy | **338,427** | 448,999 | 343,803 | 536,089 |
| LiquidityMarket · 31 calls | **1,553,055** | 1,561,323 | 1,556,973 | 1,565,438 |
| LiquidityMarket · Total | **1,891,482** | 2,010,322 | 1,900,776 | 2,101,527 |
| PoolShares · Deploy | **313,253** | 426,228 | 318,162 | 480,816 |
| PoolShares · 34 calls | **1,565,807** | 1,576,435 | 1,568,936 | 1,577,303 |
| PoolShares · Total | **1,879,060** | 2,002,663 | 1,887,098 | 2,058,119 |
| SharePool · Deploy | **397,225** | 546,310 | 404,011 | 571,647 |
| SharePool · 57 calls | **2,409,350** | 2,427,159 | 2,418,224 | 2,429,816 |
| SharePool · Total | **2,806,575** | 2,973,469 | 2,822,235 | 3,001,463 |
| Pool + tokens · Deploy | **768,646** | 1,050,310 | 790,505 | 977,075 |
| Pool + tokens · 62 calls | **3,160,676** | 3,206,851 | 3,171,956 | 3,198,726 |
| Pool + tokens · Total | **3,929,322** | 4,257,161 | 3,962,461 | 4,175,801 |
<!-- end -->

## Compiler settings

For each workload and compiler, select the recorded build with the lowest sum of deployment and call gas. Use that build for each individual receipt, even where another build would be cheaper. The table generator recomputes all four columns from the recorded receipts and checks each candidate against the deployment, call and combined totals in its settings file.

<!-- images -->
| Receipts and builds | Hence | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| [Token](../bench/results/token_compilers/strict/gas.tsv) · [settings](../bench/results/token_compilers/strict/settings.tsv) | v00 | v48 | v50 | v37 |
| [MeasuredMarket](../bench/results/measured_compilers/gas.tsv) · [settings](../bench/results/measured_compilers/settings.tsv) | v00 | v01 | v19 | v16 |
| [DistinctMarket](../bench/results/distinct_compilers/gas.tsv) · [settings](../bench/results/distinct_compilers/settings.tsv) | v00 | v01 | v19 | v16 |
| [QuotedMarket](../bench/results/quoted_compilers/gas.tsv) · [settings](../bench/results/quoted_compilers/settings.tsv) | v00 | v01 | v18 | v07 |
| [LiquidityMarket](../bench/results/liquidity_compilers/gas.tsv) · [settings](../bench/results/liquidity_compilers/settings.tsv) | v00 | v01 | v24 | v10 |
| [PoolShares](../bench/results/pool_shares_compilers/gas.tsv) · [settings](../bench/results/pool_shares_compilers/settings.tsv) | v00 | v01 | v56 | v22 |
| [SharePool](../bench/results/share_pool_compilers/strict/gas.tsv) · [settings](../bench/results/share_pool_compilers/strict/settings.tsv) | v00 | v83 | v86 | v11 |
| [Pool + tokens](../bench/results/project_pool/holdout/gas.tsv) · [settings](../bench/results/project_pool/holdout/settings.tsv) | PoolLeanOps | solc-deploy | solar-deploy | lithe-deploy |
<!-- end -->

The pool network used a separate training history. The twelve build combinations were fixed before testing the new history. The [version manifest](../bench/results/project_pool/holdout/inputs.json) records Anvil 1.4.4 on Cancun, solc 0.9.0, Solar 0.3.1 and Lithe 0.7.0. The Lithe compiler targeted Prague. The benchmark ran the resulting bytecode on Cancun like every other build. Gas includes calldata, refunds and nested calls inside the parent transaction. The harness compares outcomes, return data, logs and nested calls. Separate state checks are excluded.

The pool comparison uses Hence's compact layout, solc via IR with one optimizer run, Solar's size profile for the pool and gas profile for the tokens with one run, and Lithe's eager pool with the mapping token. The standalone token comparison lets each compiler choose a different layout. See the settings links for the exact options and byte lengths where recorded.

## How to reproduce

Run `python3 website/gas.py` to check the tables against the stored measurements. To repeat the pool network experiment, use a clean Linux x86-64 checkout with Python 3.11+ and the [quickstart tools](index.md). The first command installs the [pinned compilers and Anvil](../bench/toolchain.py) in `.work/bench` and verifies their checksums.

```sh
python3 -B bench/toolchain.py
for name in PoolAuto PoolMinimax PoolLeanOps; do
  hence build examples/fixed/$name.json .work/$name --engine project --trust native
done
spec=bench/results/project_pool/holdout/PoolLeanOps.json
hence build "$spec" .work/PoolBoth --engine project --trust native
python3 -B bench/project_pool_compilers.py .work --holdout --check \
  --linked .work/PoolBoth --lean .work/PoolHeld.lean
```

To repeat the standalone token run, use `python3 -B bench/token_compilers.py --write --output .work/token-gas` and compare `.work/token-gas/strict/gas.tsv` with the [recorded receipts](../bench/results/token_compilers/strict/gas.tsv). The harness executes 58 distinct bytecode pairs. The generated `minima.tsv` can switch builds between transactions. Use `settings.tsv` to select a single build for comparison.

The ranking depends on the transaction mix and optimizer settings. For instance, Solar's call-optimized build beats PoolLeanOps on 31 of 62 individual calls. The measurements cover these histories only. See [what the proof covers](verification.md) for the separate guarantees about bytecode behavior.
