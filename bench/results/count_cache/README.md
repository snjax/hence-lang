# CountCache transactions on Cancun

From the repository root with the project Lean toolchain on x86-64 Linux, run

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=1 python3 bench/count_cache.py --check
```

The default run builds [Count](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Count.lean) and
[CountCache](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/CountCache.lean) using `scripts/hence_alpha.py build`
with `--engine fixed --trust native`. Use trusted Lean sources. To verify existing
packages with `hence.py verify`, add `--packages .work` for `.work/CountFixed` and
`.work/CountCache`. Replace `--check` with `--write` to regenerate the results.

## Results

[calls.tsv](calls.tsv) takes the lowest gas per transaction for each compiler.
[summary.tsv](summary.tsv) chooses one configuration per compiler for the
cache deployment and all 15 transactions against Count, including six reverts.
A positive difference means Fixed spent more gas. The common Count deployment
(70,324 gas), counter increments, rejected deployments and mock transactions
are excluded from this total. [measurements.json](measurements.json) records
the versions, hashes, assumptions, inputs, expected states and gas for all
17 reference settings. Identical bytecode pairs share one measurement.

| Transaction | Fixed | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| Deploy cache | 95,688 | 109,499 | 96,513 | 106,376 |
| First nonzero refresh | 50,578 | 50,676 | 50,599 | 50,697 |
| Refresh unchanged value | 30,678 | 30,776 | 30,699 | 30,797 |
| Read cached value | 23,366 | 23,420 | 23,343 | 23,366 |
| Refresh with 33-byte reply | 28,501 | 28,721 | 28,571 | 28,679 |

The Fixed runtime is 90 bytes after using MSIZE for known memory widths
and inlining single-use blocks. Solar uses 92. Fixed saves 825 gas on
deployment and 21 on each successful refresh. Each cache read costs 23
more. The difference over the whole history is 114 gas in Fixed's favor
(492,630 versus 492,744). Fixed spends 100 gas on the transient read even
on rejected value and unknown selector inputs.

## What the runner checks

* [Solidity](../../fixed_profile/CountCache.sol) and
  [Lithe](../../fixed_profile/CountCache.lithe) declare the same nonpayable
  address constructor, read and update ABI. The toolchain uses solc legacy
  and viaIR, Solar gas and size, with four optimizer budgets each, and Lithe
  once targeting Prague. All images run on the same Cancun Anvil.
* Each history starts from an isolated snapshot. Two actual creations place
  the peer and cache at identical addresses across builds. Receipt gas includes
  intrinsic cost and refunds. Every refresh starts a new transaction with a
  cold peer. Calls check exact outputs or empty reverts, empty logs, persistent
  slots, ETH balance and public reads. Extra runtime calldata is accepted.
  Truncated, unknown and value-bearing calls are rejected.
* Traces check a transient read on each valid entry. Refresh sets the same key
  to one before the four-byte `count()` STATICCALL. On success it stores the
  result and clears the lock. A separate static entry probe uses a temporary
  caller override in `debug_traceCall` and checks that refresh fails before
  reaching the peer. Probe gas is excluded.
* A second deployed peer calls back into `cached()` during refresh. This
  nested read must revert. The peer then replies with 0, 31, 32, 33 or 64
  bytes, or reverts with a full word. Only a successful 32-byte reply commits
  a change. Lithe materializes the returned bytes while the Solidity assembly
  requests up to one word and checks the full return size. Very large replies
  and gas exhaustion are outside this test.
* All constructors reject value, dirty address bits and a short argument.
  A separate probe records that Fixed rejects one extra constructor byte
  while all reference builds accept it. That case is excluded from timing.

Each Fixed delivery uses seven additional `native_decide` facts. CountCache
uses the `abi-only` profile with `Coverage.SupportedSeries` and
`Timed.TotalWithPeers`. Running it with Count checks the recorded histories.
The benchmark makes no claim of formal composition with that peer or of
universal equivalence of the reference programs.
