# Dense address pairs

An isolated experiment for a single directed relation in a local account book.
It has no CLI option, package verifier, migration or Lean certificate. The npm
bundle excludes this directory. The regular storage backend stays unchanged.

From the repository root, use the project toolchain with `requirements-solvers.txt`
installed and Cancun Anvil on PATH. Build the engine's Lean dependencies first,
as for a source-book build.

```sh
PYTHONPATH=scripts:. LEAN_NUM_THREADS=2 python3 -B experiment/dense/check.py
```

## Layout and obligation

Let `U = 2^160`. The first two banks hold scalars and balances. Directory entry
`storage[2U + major]` is either zero or a row base. The allocation count lives at
`3U`. The first nonzero assignment for an unseen major address increments that
count and stores `(count + 3) * U` as the new row base. The cell key is the base
plus the other 160-bit address. The owner and spender variants choose opposite
axes of the same ordered relation. A missing row reads as zero. Zero grants,
revocations and spends never allocate or recycle a row.

Representability requires at most `2^96 - 4` major addresses **ever** granted
a nonzero cell. At capacity only a nonzero assignment to an unseen major reverts
because of this limit. Existing rows still work. Using this scheme for a
specification without that restriction requires an explicit history premise or
a separate reachability proof. It cannot be installed over a populated hash
layout without a verified migration.

## What the experiment checks

- `layout.py` builds local untyped books from the normal Lean-inferred plans. It
  reuses the Fixed account moves, event schedule and width checks. A single
  dispatcher and the same optimizations apply to all three measurements.
- `replay.py` executes all forward paths of each linked **pair fragment** in a
  small Python symbolic interpreter. Z3 checks coverage, return stack, rejection
  and the exact value at an arbitrary storage slot against independent table
  operations. A solver timeout or an unsupported instruction fails the run.
  Fragment boundaries and operation identity come from the generator. The
  starting stack is empty, inputs are decoded addresses and words, the frame is
  writable, and gas is abstracted away.
- Separate induction steps check that directory entries are unique, aligned
  and within the frontier, that unused rows stay zero, and that a write
  preserves an arbitrary different logical pair. The constructor must start
  with the empty table and write only within the first two banks. A negative
  control drops freshness, revealing a stale cell when a new row becomes live.
- `check.py` repeats inference after renaming the delegated endpoint and making
  the maximum approval finite. Both axes and both policies exercise 40 paths
  in total. Corrupting the directory bank, capacity check or debit in each
  original image must yield a counterexample.
- A separate Cancun test deploys all three original-policy images and checks
  ABI values, logs, balances, aliases, absent rows, failed debits and rollback.
  To exercise exhaustion it sets the counter to one below capacity with
  `anvil_setStorageAt`. This models a sparse valid directory at the boundary,
  without generating the preceding transaction history.

These are standalone Z3 checks under the Python interpreter and its assumptions.
Anvil tests sample full executions. Neither establishes the complete Lean EVM
claim for the generated images. Linking these checks to source interpretation,
entry and exit code, constructor, static calls and histories remains open.

## Measurements

The first two-operation prototype compared a branch on an empty row with a
reserved zero row in a high-bit bank. The reserved-row variant cost 26,084 gas
on an absent read versus 23,982 with the branch and saved 7 gas on a populated
read. It also halved the directory capacity. The full experiment uses the branch.

The table below uses `examples/fixed/Token.hence` and supply 100. Runtime is in
bytes. Gas is each Anvil receipt's `gasUsed`, including calldata, deployment
inputs where applicable and any refund. Getter measurements use transactions.
The experiment keeps the dispatcher and event schedule fixed for a fair
comparison. Optimized CLI builds use a separate layout search.

| Operation | Hash | Owner | Spender |
| --- | ---: | ---: | ---: |
| runtime | 653 | 712 | 714 |
| deploy | 239206 | 251967 | 252399 |
| absent | 24140 | 24093 | 24093 |
| zero | 25872 | 25749 | 25753 |
| absent spend=0 | 30828 | 30647 | 30643 |
| absent spend fails | 24433 | 24337 | 24333 |
| first | 45784 | 90057 | 90061 |
| present | 24140 | 26202 | 26202 |
| repeat | 25884 | 27958 | 27958 |
| change | 28684 | 30758 | 30758 |
| extra owner | 45784 | 72957 | 47858 |
| extra spender | 45772 | 47846 | 72949 |
| self-approval | 45784 | 47858 | 72961 |
| spender zero | 45544 | 47618 | 72721 |
| last address | 45784 | 47858 | 72961 |
| transfer self | 26106 | 26106 | 26106 |
| spend self | 31652 | 33715 | 33715 |
| registered spend=0 | 30828 | 32891 | 32891 |
| spend finite | 51540 | 53603 | 53603 |
| unlimited | 46156 | 48230 | 48230 |
| spend unlimited | 36440 | 38503 | 38503 |
| balance rejection | 26688 | 28745 | 28745 |
| revoke | 23872 | 25946 | 25946 |
| finite without enough balance | 28684 | 30758 | 30758 |
| rollback | 29488 | 31545 | 31545 |
| restore | 28684 | 30758 | 30758 |
| dirty owner | 22750 | 22750 | 22750 |
| last row | — | 73329 | 73333 |
| capacity rejection | — | 26092 | 26096 |
| zero at capacity | — | 25749 | 25753 |
| reuse at capacity | — | 30758 | 30758 |
