# SharePool and two tokens on Cancun

[History of Pool](history.jsonl) begins with three deployments on the new Anvil chain. Bytecode Token is deployed twice. The SharePool constructor receives the addresses of both tokens. In the CREATE lines, the constructor's arguments are recorded, the returned runtime is verified with the [draft](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Pool.json) image. The name of the client’s role for reading history is `pool`.

Once deployed, participants send six transactions to the tokens and the 57 pool. All 13 pool methods are called. Two participants deposit and withdraw liquidity, exchange tokens in both directions and transfer shares directly and by permission. In the 23 transaction, the first token is successfully debited, the second rejects the debit. After revert, both balances and both allowances are checked. In an 65 transaction, the recipient of the shares takes both reserves, then the other participant reopens the pool.

| Transactions | Number of | gas |
|---|---:|---:|
| Deployment | 3 | 852 993 |
| Direct Token calls | 6 | 285 084 |
| SharePool calls | 57 | 2 414 605 |
| Totally. | 66 | 3 552 682 |

[gas](gas.tsv) includes all top-level receipts, including 26 reverts. The 41 invested STATICCALL and 26 CALL have already been paid for in pool transactions. Separately, 866 state checks through eth_call are performed. All nine [pool-pools](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/SharePool.scope.json) and two of the five [tokens](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Token.scope.json) are used. The other three refer to a different pool address.

## Re-launch

From the root of the Linux x86-64 repository with the project environment installed, run the following commands. For the package already assembled, skip `build`.

```sh
python3 -B bench/toolchain.py
python3 -B scripts/hence_alpha.py build examples/fixed/Pool.json .work/Pool --engine project --trust native
python3 -B bench/project_pool.py .work/Pool --check
```

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/project_pool.py) compares images, ABI, the hash of the certificate source, and repeats the history on Anvil. The `--check` flag checks for a byte match between history, gas and [metadata](inputs.json). It's a measurement of one sequence. For independent rebuild and certificate validation in Lean, replace `build` with `verify` in the command above.

## Comparison of three deployments and 63 calls

**PoolLeanOps** is cheaper than the best of the nine reference pairs chosen in terms of the sum per 32 180 gas. Of these, 21 859 is for deployment and 10 321 is for calls. At least **PoolMinimax** calls. Its deployment is more expensive than the `solar-deploy` on the 6 044, but on calls it saves the 8 432 relative to the `solar-calls`. All the lines below correspond to the entire builds.

| Couple | Three deployments. | 63 call | Totally. |
|---|---:|---:|---:|
| [PoolLeanOps](compact/inputs.json) | 768 754 | 2 693 007 | 3 461 761 |
| [PoolAuto](auto/inputs.json) | 774 162 | 2 693 397 | 3 467 559 |
| [PoolMinimax](minimax/inputs.json) | 796 657 | 2 690 436 | 3 487 093 |
| solar-deploy | 790 613 | 2 703 328 | 3 493 941 |
| solar-calls | 837 538 | 2 698 868 | 3 536 406 |
| solc-deploy | 1 050 418 | 2 726 714 | 3 777 132 |
| lithe-deploy | 977 183 | 2 719 628 | 3 696 811 |

The table for each other compiler shows the pair with the lowest sum. The Solar separately gives the best result among the standards for calls. [All 12 builds](compilers/settings.tsv) shows separately the cost of the pool constructor, both token constructors, pool calls, and direct token calls. In [check-out](compilers/gas.tsv), PoolLeanOps is inferior to `solar-deploy` in 19 cases (maximum 93 gas on `transferFrom`), `solar-calls` in 27 (193 on `quoteY`), `solc-deploy` in two (1 on `totalShares`), `lithe-deploy` in seven (45 on `totalShares`). PoolMinimax vs. `solar-calls` has four losses on the direct `approve` token and five on the `transferFrom` pool.

In all three Fixed profiles, after [removal](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/fixed_continuations.py) at the end of `addLiquidity`, the pool image became shorter by four bytes. Executable code dimensions are now 1 312, 1 337 and 1 441 bytes in the order of table rows. Relative to the tables in `ce9998c7`, the deployment fell in price on 870, 864 and 864 gas. Two successful `addLiquidity`s (Nos. 25 and 26) have fallen in price on the 11 gas each. The remaining calls and token code (438 bytes) are preserved.

### Choices and Limits of Comparison

- For each of the solc 0.9.0, Solar 0.3.1 and Lithe 0.7.0, the stand independently selects the [pool](../share_pool_compilers/strict/settings.tsv) and [token](../token_compilers/strict/settings.tsv) settings that minimize one metric in the individual series. Metrics: Deployment, Calls, and Amount. These pairs receive the suffixes `-deploy`, `-calls`, `-total`. A complete review of the combinations was not carried out. The Fixed uses the frequencies of this history. There is no separate control sample here.
- The stand reassembles benchmarks, compares ABI, selectors and hashes of the creation and execution code with individual series. All images are run on Cancun (Lithe has the goal of compiling Prague). The contractor starts a new chain for each option. In CREATE, the 32 token has a byte of arguments, the 64 pool. Executed creation code and returned code are verified for each image. The comparison is limited to precise arguments. Standards allow extra bytes after them, Fixed projects check the exact length.
- Each assembly matched senders, addresses, arguments, gas limits, statuses, responses, events, order, types and results of embedded calls. Additionally, Anvil confirmed [866 status checks](compilers/inputs.json) out of the measurement. The gas deposited is not added separately. The number of units of gas transmitted to the child call may vary.
- The `--lean` flag checks through [ProjectReplay.firstFailure](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/ProjectReplay.lean) all 66 receipts of each build with one input sequence, including constructors, result code, effects, nested calls and gas cost. Comparison trusts the `native_decide`. Deployment addresses are given, signatures, sender nonces, and ETH payment are not modeled. The theorem refers to this sequence. It does not prove that the DSL reference programs match other inputs. Fixed certificates are checked when building projects.

### Reproduction of comparison

After installing the tools, run from the root of the project

```sh
for name in PoolAuto PoolMinimax PoolLeanOps; do
  python3 -B scripts/hence_alpha.py build examples/fixed/$name.json .work/$name --engine project --trust native
  python3 -B bench/project_auto.py $name .work/$name --check
done
python3 -B bench/project_pool_compilers.py .work --check --lean .work/PoolReceipt.lean
```

The path for the `--lean` should be clear. Without this parameter, [stand](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/project_pool_compilers.py) only compares to Anvil. If after changing the generator, the certification stops at the old gas price, prepare preliminary measurements in the new catalog.

```sh
python3 -B bench/project_pool_compilers.py .work/PoolDraft --prepare-gas
for mode in auto minimax compact; do
  diff -u bench/results/project_pool/$mode/gas.tsv .work/PoolDraft/$mode/gas.tsv
done
```

This command checks the observed behavior on Anvil and leaves the archive intact. After checking for differences, transfer the agreed tables to the appropriate directories. Repeat build and compare with `--write` instead of `--check` to update reports.
