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

| Transaction | Fixed | Best local | Best guarded |
|---|---:|---:|---:|
| Count deployment | 71,188 | 67,367 | 70,175 |
| Initial count read | 23,344 | 23,228 | 23,343 |
| First increment | 43,753 | 43,412 | 43,653 |
| Buckets deployment | 191,426 | 164,845 | 176,603 |
| First move | 52,340 | 52,021 | 52,240 |

* The linear dispatcher and inlined exits shrink Count from 148 to 82
  runtime bytes. Its dispatch prefix including the transient read and
  rejection now takes 34 bytes. Compared with the indexed build at `99b32bc8`,
  deployment saves 14,188 gas, each successful read saves 43 and each
  successful increment saves 20. The unknown selector costs 15 more.
* Count's full history costs 415,026 gas. This beats guarded solc and
  Lithe by 8,621 and 1,562 respectively but trails guarded Solar by
  2,351. The [auto compiler](../auto_count/README.md) also runs the same
  Count history, with its own policy for static calls.
* Buckets keeps its 158-byte indexed prefix. The three emitters share
  one `Updated` topic and LOG instruction. Inlining short exits after
  sharing the emitters shrinks the runtime from 436 bytes at `3678c312`
  to 433, saves 660 gas on deployment and 12 on each of 15 successful
  calls. Compared with `c17a3ed9` before both optimizations, deployment
  saves 16,014 gas and 40 calls save 118. The full history now costs
  1,220,212 gas. It beats guarded solc by 45,775 and trails guarded
  Solar by 16,556 and guarded Lithe by 11,640. Of the 32,196 gap to
  local Lithe, deployment accounts for 26,581.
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
