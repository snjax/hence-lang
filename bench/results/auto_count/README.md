# Scalar Count with the auto compiler

On x86-64 Linux with the project Lean toolchain, from the repository root run

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=1 python3 bench/fixed_profile.py --engine auto --check
```

This builds [Count.hence](../../../examples/auto/Count.hence) with
`scripts/hence_alpha.py build SOURCE DIR --engine auto --trust native`. Use
`--packages DIR` to verify an existing `DIR/Count` with that policy,
or `--write` in place of `--check` to update the measurements. The
certificate relies on 23 additional `native_decide` facts. The count and
pinned tool versions appear in [measurements.json](measurements.json).

The [Fixed procedure](../fixed_profile/README.md) supplies the same two
constructor transactions and 14 calls. The runner checks that inputs,
expected results and all 34 reference builds match that dataset. It
repeats the transactions on Anvil Cancun. Ordinary calls must match on
revert or success, output, logs, balance, total and the count view.

[summary.tsv](summary.tsv) includes the successful deployment and all 14
calls with one optimizer setting per compiler and guard policy.
[calls.tsv](calls.tsv) shows independent per-transaction minima. Positive
differences mean the generated contract costs more.

* Deployment uses 66,637 gas for 62 runtime bytes, 730 below Solar.
  The complete history costs 407,911 gas. The cheapest single reference
  configuration, local Solar gas/1, costs 408,531.
* The initial read uses 23,217 gas, 11 below Solar. The first increase
  uses 43,410, only 2 below Lithe. All six successful calls cost less
  than the best local reference on these inputs.
* Empty calldata and a truncated count call cost 26 more than solc.
  Calls with value cost 53 more than Solar. A short increase and an
  unknown selector cost 2 less than the best local reference.
* Both overflows cost 97 gas more than Lithe. The generated update preserves
  the specified static failure even on overflow. Its failing path writes
  the unchanged slot at PC 49 (100 gas for the warm SSTORE) and reverts
  at PC 53. Under STATICCALL this raises `StateChangeDuringStaticCall`,
  consuming the remaining child gas. The local references and guarded
  Solar revert before any store. The static probes are outside the gas
  totals.
* Auto and all reference constructors accept the separate extra-byte
  probe. Fixed rejects it. The measured deployment has no constructor
  arguments.
