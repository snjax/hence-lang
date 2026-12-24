# ThreePool on Cancun

[History.](history.jsonl) covers all [limit-test](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_three_pool_limits.py) transactions on the new Anvil chain. Each of the 38 pool methods has been successfully executed at least once. There are also four reverts in the history. For example, in an 17 transaction, an `transferFrom` invested returned success, then the pool rolled back the exchange. The call is visible on the track, and the receipt does not contain events.

| Transactions | Number of | gas |
|---|---:|---:|
| Deployment of five contracts | 5 | 3 203 809 |
| Pool assignment by LP issuer and three permits | 4 | 164 858 |
| Pool calls | 55 | 2 748 518 |
| Totally. | 64 | 6 117 185 |

[gas cost](gas.tsv) is taken from receipts. The 26 nested CALL and 21 STATICCALL are already included in the cost of pool calls. The limit of each of the 55 transactions pool is equal to the base value of the transaction with its calldata plus `frame` from [report](report.json). The terms of the boundaries are listed in the report. Repeating this sequence alone does not prove that limits are sufficient for all states.

## Data format

[Exporter](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/anvil_history.py) reads blocks in order from the beginning of the chain. Each row has the `timestamp` block time in seconds, gas limit, call details, `logs` receipt events, and `children` nested calls. There's one level of nesting in this history. In CREATE lines, the `input` field stores only the constructor's arguments. The exporter checks the initial code and the returned image before writing the `output: "runtime"` label.

[manifesto](inputs.json) specifies the paths from the root of the repository, the dimensions and SHA-256 of the decoded bytecode. Deployment order - `coin0`, `coin1`, `coin2`, `lp`, `pool`. They correspond to the image indexes `[1, 1, 1, 2, 0]`. All three coins use the same Token code. The first four designers have no arguments. The pool receives the address of the owner, the addresses of the three coins and LP, then 2000, 4000000 and 5000000000.

## Re-launch

From the root of the repository on Linux x86-64, run the following commands: the saved bytecodes and report are enough to check on Anvil without building Lean.

```sh
python3 -B bench/toolchain.py
python3 -B bench/three_pool_history.py --check
```

To check for independently assembled images, use the new paths to the package and report. If they're already created, skip the first two commands.

```sh
python3 -B scripts/verify_three_pool.py Hence/DSL/ThreePool .work/ThreePool --export
python3 -B scripts/three_pool_gas.py --runtime .work/ThreePool/runtime.hex --export .work/ThreePoolGas
python3 -B bench/three_pool_history.py --package .work/ThreePool --report .work/ThreePoolGas/report.json --check
python3 -B scripts/test_three_pool_limits.py
```

The [Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/three_pool_history.py) with the `--check` requires a byte match of all artifacts. The `--write` flag records them from a local build. The latter command separately compares trails, events and roots of storage facilities on a large budget and with limits from the report.
