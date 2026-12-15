# Fixed contract gas on Cancun

From the repository root on x86-64 Linux with the project Lean toolchain, run

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=1 python3 bench/fixed_profile.py --check
```

The runner builds [Count](../../../examples/fixed/Count.lean) and
[Buckets](../../../examples/fixed/Buckets.lean) with `scripts/fem.py build
SOURCE DIR --engine fixed --trust native`. Pass `--packages .work` to run
`fem.py verify` on existing `.work/Count` and `.work/Buckets` packages
instead. Both routes check the delivery theorem and record the count of
additional trusted `native_decide` facts (seven per package in this run).
Fixed executes the local Lean source, so use trusted sources. Use `--write`
to refresh the data.

## Reading the results

[summary.tsv](summary.tsv) selects one configuration for deployment plus
the whole history, including all reverted calls. [calls.tsv](calls.tsv)
takes independent minima per transaction. A positive difference means
Fixed consumed more gas. A separate failed deployment with value is shown
only in the per-transaction comparison. [measurements.json](measurements.json)
records the inputs, expected state after every step, source and bytecode
hashes, tool versions and results for every build. Identical bytecode pairs
share one measurement.

* Fixed Count costs 85,376 gas to deploy, 18,009 above the best local
  reference. Its first increment costs 43,773 versus 43,412 for Lithe.
* Fixed Buckets costs 210,350 to deploy. It beats solc by 10,019 on
  deployment but costs 45,505 more than Lithe. Deployment contributes
  45,505 of the 51,485 difference for the whole history with Lithe.
* The Fixed dispatcher occupies 91 and 171 bytes through the last selector
  bucket, including transient entry checks and rejection. Smaller tables
  could use a compact decision tree. Buckets also repeats the 32-byte
  Updated topic three times. Sharing the event tail could save code.
* Both examples have no external calls. The Fixed transient instructions
  alone cost 100 gas on a successful read and 300 on a successful update.
  This column uses opcode traces on the same pre-state. Removing those
  checks would require a proof that the contract cannot expose a locked
  state and that static failures retain the intended semantics.

## Scope of comparison

Each [reference](../../fixed_profile) has a local build and a guarded build
with the same source-level transient checks around reads and updates.
Per policy the toolchain runs solc legacy and viaIR, Solar gas and size
with four optimizer budgets each, and Lithe once. Lithe targets Prague.
All transactions run on the same Cancun Anvil, with isolated snapshots
and no edits to deployed code or slots. Gas comes from receipts including
intrinsic costs and refunds. These are differential tests of the references.

The test checks selectors, ABI types, mutability and event indexing. Both
constructors take zero arguments, reject value and initialize via the
same sender. The histories use identical calldata, callers and values,
including runtime trailing bytes, truncated calls, unknown selectors,
overflow, excessive debits, authority changes and dirty addresses.
Count has 14 calls and Buckets has 40, including seven emitted logs.
The harness checks output or empty revert, exact logs, all declared slots,
public views and contract ETH balance after each transaction.

Two additional probes are outside the gas totals. Fixed rejects an extra
initcode byte, while the reference constructors accept it. A temporary
caller wrapper in `debug_traceCall` tests STATICCALL separately. Successful
updates become static exceptions. On a rejected update a transient write
before the check can turn an ordinary revert into an exception consuming
the remaining frame gas. For example, guarded Solar Count eliminates the
first write and still reverts on overflow. The JSON records these
exceptions per build. No equality of these exceptional paths is assumed.
