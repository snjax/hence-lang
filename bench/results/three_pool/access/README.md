# ThreePool with accessList on Cancun

[history-running](history.jsonl) has access lists for 4 of 5 deployments and 9 of 59 calls. On the same bytes and with the same initial frame budgets, it turned out on **26 800 gas is larger**. On five calls, the warm-up paid off, including the `add_liquidity` with seven nested calls (−900) and the revert `exchange` after the successful `transferFrom` (−400).

| Phase | [Normal scenario](../gas.tsv) | [With lists.](gas.tsv) | Difference |
|---|---:|---:|---:|
| Deployment of five contracts | 3 203 809 | 3 218 009 | +14 200 |
| Appointment of issuer and issuance of permits | 164 858 | 169 358 | +4 500 |
| 55 pool calls | 2 748 518 | 2 756 618 | +8 100 |
| **Totally.** | **6 117 185** | **6 143 985** | **+26 800** |

[Generator](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/three_pool_history.py) reproduces [baseline](../README.md), returns Anvil to the image before the first deployment, and repeats the same operations. It calculates slots balances and permissions to addresses from the first run. In step 13, only the addresses of the two coins are listed, in step 15, the keys of their storage are added. Steps 2 and 63 repeat both the address and the key. The order and repetitions are checked against the lists of blocks. In these two transactions, two addresses and three key inputs are paid in full, 10 500 gas per transaction. Warming up the single slot saved 2 100 when creating the coin and 2 000 when reading the owner.

The transaction limit is increased by 2 400 for each entry of the address and 1 900 for each key. [manifesto](inputs.json) shows this surcharge and the difference in receipts for each modified step. On all 64 steps, initial frame budgets, results, errors, embedded calls and events are checked. After each deployment and direct access to the token, the root of the depository of the affected contract is checked, after each pool call, the roots of all five are checked. The track has one level of nested calls, including CALL and STATICCALL. The cost of the summons is already included in the receipt. The effect comparison does not include the sender’s fee and is not generalized to other scenarios.

## How to repeat

To run from the root of the repository, you have enough saved bytes and a report, and the first command installs fixed versions of the tools if they don't already exist.

```sh
python3 -B bench/toolchain.py
python3 -B bench/three_pool_history.py --access-list --check
```

The `--write` flag instead of `--check` updates only the files in this directory. To check the history in Lean, transfer the same directory to `--replay`. If you have a ready-made `three-pool-linked` package, specify its path to `package` and skip the build.

```sh
history=bench/results/three_pool/access
package=.work/PoolAccess
python3 -B scripts/hence_alpha.py build Hence/DSL/ThreePool "$package" \
  --engine three-pool-linked --trust native --replay "$history"
python3 -B scripts/hence_alpha.py verify Hence/DSL/ThreePool "$package" \
  --engine three-pool-linked --trust native --replay "$history"
```
