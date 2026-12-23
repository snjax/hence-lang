# Gas benchmarks

Deploying a pool and two tokens, then sending 62 transactions, cost 3,929,322 gas with Hence. The closest build was Solar at 3,962,461. For the [Alpha.2 token](#token-transfers), Solar cost 50,572 gas less than Hence. The [Token.hence account book](#tokenhence-on-cancun) saved 11,450 gas against Solar on the same workload.

These tables use archived Cancun receipts. The [Alpha.3 checks](../ALPHA.3.md#results-at-the-alpha-freeze) did not rerun every workload. Neither token comparison measures [indexed Auto](cli.md#check-an-indexed-token).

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

Of the 327,839 gas saved over solc, **281,664 came from deployment**. Across all 62 calls the difference was 46,175 gas, or 1.4%. Against the Solar build with the lowest **combined** cost, Hence saved 21,859 on deployment and 11,280 across calls. Against Solar's lowest **call** cost, the margin shrinks to [4,235 gas](#independent-gas-targets).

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

The [account book](../examples/fixed/Token.hence) has the same six methods. The default compiler uses [cold storage estimates](fixed.md#optimizing-for-a-workload) to choose a shortcut for zero transfers while preserving the event. It receives neither history. The strict history includes seven zero transfers. The positive history changes each of these amounts to one.

<!-- book -->
| Gas | Default | `--expected-calls 0` | Best Solar |
|---|---:|---:|---:|
| Deploy | 191,822 | **190,310** | 193,301 |
| Strict, 47 calls | **1,415,995** | 1,458,203 | 1,418,290 |
| Strict, deploy and call | **1,607,817** | 1,648,513 | 1,619,267 |
| Positive, 47 calls | **1,474,347** | 1,475,669 | 1,475,808 |
| Positive, deploy and call | 1,666,169 | **1,665,979** | 1,670,892 |
<!-- end -->

The default runtime is 433 bytes. It saves 11,450 gas against Solar on the strict total and 4,723 on the positive total. Pricing deployment alone produces a 426-byte runtime. On the positive history this saves 1,512 gas at deployment and costs 1,322 more across the calls.

Passing the strict history at build time reproduced the default bytes. Passing the positive history reproduced the smaller image. Verification uses the source and package alone. Each Solar row reports its own minimum over the pinned settings, with one image per total. See the [receipts, assumptions and reproduction commands](../bench/results/token_compilers/book/README.md) for the comparison with solc, Solar and Lithe.

## Independent gas targets

For each history, one Hence build must beat **both** the cheapest deployment and the cheapest complete call sequence from each of solc, Solar and Lithe. A tie with any of these compilers fails. The separate Alpha.2 comparison is required and allows ties. A pair of image names or byte counts gives the deployment winner first and the call winner second. The successful and reverted gas columns split the call winner's receipts. The Losses column counts individual calls where that build beat Hence. The [detailed report](#how-to-reproduce) also lists calls won by other builds. For example, Solar `v04` saves 13 gas on `supply` in both token histories and solc `v57` saves 514 gas on `transferFrom.allEqual` in Positive.

<!-- performance -->
| History | Build | Deploy | Runtime B | Successful | Reverted | Calls | Losses |
|---|---|---:|---:|---:|---:|---:|---:|
| Strict | Hence · Default | 191,822 | 433 | 1,136,891 | 279,104 | 1,415,995 | — |
| Strict | solc · v19 / v57 | 252,054 | 705 / 1,276 | 1,145,821 | 281,523 | 1,427,344 | 1 |
| Strict | Solar · v21 / v56 | 193,301 | 438 / 495 | 1,138,601 | 279,689 | 1,418,290 | 15 |
| Strict | Lithe · v09 / v37 | 202,768 | 481 / 509 | 1,140,772 | 280,144 | 1,420,916 | 4 |
| Strict | Alpha.2 · v00 | 202,374 | 482 | 1,185,980 | 281,485 | 1,467,465 | 0 |
| Positive | Hence · Default | 191,822 | 433 | 1,156,815 | 317,532 | 1,474,347 | — |
| Positive | solc · v19 / v27 | 252,054 | 705 / 1,140 | 1,165,463 | 319,517 | 1,484,980 | 0 |
| Positive | Solar · v21 / v56 | 193,301 | 438 / 495 | 1,157,829 | 317,979 | 1,475,808 | 16 |
| Positive | Lithe · v09 / v37 | 202,768 | 481 / 509 | 1,160,601 | 318,494 | 1,479,095 | 5 |
| Positive | Alpha.2 · v00 | 202,374 | 482 | 1,164,522 | 320,415 | 1,484,937 | 0 |
| Pool | Hence · PoolLeanOps | 768,646 | 2,188 | 2,925,541 | 235,135 | 3,160,676 | — |
| Pool | solc · solc-deploy / solc-calls | 1,050,310 | 3,471 / 5,315 | 2,966,017 | 240,173 | 3,206,190 | 1 |
| Pool | Solar · solar-deploy / solar-calls | 790,505 | 2,284 / 2,501 | 2,928,887 | 236,024 | 3,164,911 | 31 |
| Pool | Lithe · lithe-deploy | 977,075 | 3,146 | 2,959,558 | 239,168 | 3,198,726 | 8 |
| Pool | Alpha.2 · PoolLeanOps | 768,646 | 2,188 | 2,925,541 | 235,135 | 3,160,676 | 0 |
<!-- end -->

The same Default image saved 2,295 gas on the strict calls and 1,461 on the positive calls against Solar. The historical baselines come from the [builds selected in v0.1.0-alpha.2](https://github.com/snjax/hence-lang/blob/b02b721f89c32cc1ba2291694c73dd9f36c05df0/docs/gas.md#L97-L109).

- Alpha.2 published Strict receipts for the **token** image `v00`. We replayed those same bytes on both archived histories. The [Positive receipts for v00](../bench/results/token_compilers/alpha/positive.tsv) are a new measurement. Default saved 10,552 gas at deployment and 51,470 on Strict calls or 10,590 on Positive calls.
- The **pool** ties alpha.2 on all 65 transactions. [PoolLeanOps](../bench/results/project_pool/holdout/PoolLeanOps.json) reproduces the same creation and runtime bytes for SharePool and two Token.lean deployments. Runtime size includes both 438-byte tokens. A pool linked to the 433-byte Token.hence remains unmeasured.

Compare individual calls in [Default](../bench/results/token_compilers/book/receipts.tsv), [strict](../bench/results/token_compilers/strict/gas.tsv), [positive](../bench/results/token_compilers/mixed/positive.tsv) and [pool](../bench/results/project_pool/holdout/gas.tsv). Each compiler has three frozen pool combinations. A suffix such as `-calls` identifies the objective on the training data. Another combination can win on the held-out history.

## Eight workloads

In the archived comparison, Hence has the lowest combined cost in seven workloads. All seven are related AMM examples. Solar wins the standalone token workload. Compare columns within a row. Only the last workload includes deployment of both external tokens.

The seven standalone workloads record source hashes that match the [alpha contracts at ae9fb558](https://github.com/snjax/hence-lang/tree/ae9fb55879bcf7b03813a0e9868c35c68635e42b/examples/fixed). The example links below open the current sources, which reflect the namespace change from `FormalEVM` to `Hence` and the move from `Nat` to `UInt` for arithmetic.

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

The eight-workload comparison selects the recorded build with the lowest sum of deployment and call gas for each compiler. It uses that build for each individual receipt, even where another build would be cheaper. The table generator recomputes all four columns from the recorded receipts and checks each candidate against the deployment, call and combined totals in its settings file.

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

Run `python3 website/gas.py --qualify` to check the tables and both targets against stored receipts. This compares the input digests with the [published manifest](../bench/results/beta_performance.json) and lists each call that cost more in Hence for every frozen rival build and the selected Alpha.2 baseline.

The manifest pins archived data relative to `bench/results` under `inputsSHA256` and replay sources relative to the repository root under `sourceInputsSHA256`. The checker also compares `Token.hence` with the source hash in [default.json](../bench/results/token_compilers/book/default.json). We added the original replay source hashes after measurement using files identical to those at `88c16878`. Reproducing the measurements from source still requires a fresh run.

The [checker](../website/gas.py) separately pins the alpha.2 input files, Strict gas and pool gas. It hashes the decoded [creation](../bench/results/token_compilers/alpha/creation.hex) and [runtime](../bench/results/token_compilers/alpha/runtime.hex) bytes against the [v00 image hashes](../bench/results/token_compilers/strict/inputs.json). This identifies the benchmark bytecode independently of source renames and compiler changes. With the release tag available locally, verify the original inputs and receipts with `git diff --exit-code v0.1.0-alpha.2 -- bench/results/token_compilers/strict bench/results/token_compilers/mixed bench/results/project_pool/holdout`.

To regenerate the proofs and check their digests too, use a clean Linux x86-64 checkout with Python 3.11+ and the [quickstart tools](index.md). Choose a new output directory. The first command installs the [pinned compilers and Anvil](../bench/toolchain.py) in `.work/bench` and verifies their checksums.

```sh
python3 -B bench/toolchain.py
python3 -B bench/beta_performance.py .work/beta-gas
```

The [runner](../bench/beta_performance.py) builds fresh packages from your checkout and checks the Anvil measurements against the archive. For each of Strict and Positive it writes a Lean proof and native trust report under `alpha/` for `v00` and under `token/` for Default and 57 external images. `PoolHeld.lean` covers 12 pool combinations including the shared PoolLeanOps image. To run just the two alpha token checks after installing the tools, use `python3 -B bench/beta_performance.py --alpha-token .work/alpha-token`.

[ProjectReplay](../Hence/IR/Auto/Batch/ProjectReplay.lean) checks creation, runtime code, status, return data, logs, nested calls and refunded gas for each transaction. It uses `native_decide`, supplied deployment addresses and valid zero-value envelopes. Sender nonces and ETH settlement are outside this check. Anvil also checks logical state observations between transactions.

To repeat the earlier token benchmark, use `python3 -B bench/token_compilers.py --write --output .work/token-gas` and compare `.work/token-gas/strict/gas.tsv` with the [recorded receipts](../bench/results/token_compilers/strict/gas.tsv). The generated `minima.tsv` can switch builds between transactions. Use `settings.tsv` to select a single build for comparison.

The ranking depends on the transaction mix and optimizer settings. For instance, Solar's call-optimized build beats PoolLeanOps on 31 of 62 individual calls. The measurements cover these histories only. See [what the proof covers](verification.md) for the separate guarantees about bytecode behavior.
