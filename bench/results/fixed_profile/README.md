# Fixed contract gas on Cancun

From the repository root on x86-64 Linux with the project Lean toolchain, run

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=1 python3 bench/fixed_profile.py --check
```

The runner builds [Count](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Count.lean) and
[Buckets](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Buckets.lean) with `scripts/hence_alpha.py build
SOURCE DIR --engine fixed --trust native`. Pass `--packages .work` to run
`hence.py verify` on existing `.work/Count` and `.work/Buckets` packages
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

| Transaction | Fixed | Best local | Best guarded |
|---|---:|---:|---:|
| Count deployment | 70,324 | 67,367 | 70,175 |
| Initial count read | 23,344 | 23,228 | 23,343 |
| First increment | 43,648 | 43,412 | 43,653 |
| Buckets deployment | 189,266 | 164,845 | 176,603 |
| First move | 52,235 | 52,021 | 52,240 |

* Compared with the snapshots at `458876e5`, Count shrinks from 82 to 78
  runtime bytes. Deployment saves 864 gas and the 14 calls save 422.
  The full history costs 413,740 gas. Fixed beats guarded solc and Lithe by
  9,907 and 2,848 respectively, and trails guarded Solar by 1,065. Relative
  to the best local build, Solar, it costs 5,209 more.
  The [auto compiler](../auto_count/README.md) runs the same Count history
  with its own policy for static calls.
* Buckets shrinks from 433 to 423 bytes. Deployment saves 2,160 gas and
  the 40 calls save 848. The full history costs 1,217,204 gas. Fixed
  beats guarded solc by 48,783 and trails guarded Solar and Lithe by
  13,548 and 8,632. Deployment accounts for 24,421 of the 29,188 gap to
  local Lithe.
* Neither contract calls out. Fixed checks the transient lock on entry.
  After ABI checks each update stores zero in the transient slot. This
  preserves the static exception and avoids the final release store.
  Opcode traces show 100 gas in transient instructions on reads and
  200 on successful updates. Compared with the previous snapshots, each
  successful update saves 105 gas and each rejected update reaching
  the transient write saves one. Reads and malformed inputs are unchanged.

## Scope of comparison

Each [reference](../../fixed_profile) has a local build without transient
checks and a guarded build that reads a lock on entry and sets and clears
it on updates. Optimizers may remove writes. These variants let us measure
the cost of the Fixed policy for contracts without external calls.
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
