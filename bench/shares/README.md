# Shares on Cancun Anvil

Run from the repository root on x86-64 Linux with the repository Lean toolchain.

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=2 python3 bench/shares/measure.py --check
```

The runner builds [Shares](../../examples/fixed/Shares.lean) twice with
`scripts/fem.py build SOURCE DIR --engine accounts`. The main comparison
uses `--expected-calls 100`, a uniform forecast of 100 selector hits.
The control uses default dispatch. Both builds replay the certificate
in the Lean kernel. Only run the accounts profile on trusted local Lean
source. Add `--verify` to independently recheck both generated packages
with `scripts/fem.py verify SOURCE DIR --engine accounts`.

`--write` regenerates all three result files. Use
`--write --results .work/shares-baseline` to compare a compiler revision
without overwriting the checked-in results.

## Results

The 304-byte forecast build saves 13,792 gas on deployment versus the
368-byte default. The 40 calls together cost 1,487 more. Including
deployment it beats guarded solc by 31,544 gas and trails guarded Solar
by 12,462 and guarded Lithe by 3,127.

| Transaction | Forecast | Default | Guarded solc | Guarded Solar | Guarded Lithe |
|---|---:|---:|---:|---:|---:|
| Deployment | 119,208 | 133,000 | 149,815 | 111,905 | 118,963 |
| First totalSupply | 23,345 | 23,369 | 23,420 | 23,343 | 23,410 |
| First balanceOf | 23,780 | 23,782 | 23,967 | 23,837 | 23,904 |
| First joinPool | 65,924 | 65,904 | 65,988 | 65,834 | 65,924 |
| Partial leavePool | 31,758 | 31,716 | 31,889 | 31,656 | 31,778 |
| send to new recipient | 49,285 | 49,221 | 49,515 | 49,224 | 49,364 |
| Supply overflow | 25,814 | 25,794 | 23,712 | 23,552 | 23,638 |

The forecast improves both getters. Each successful send costs 64 more
gas than with default dispatch. The largest individual call gap to the
guarded builds is on `join_total_overflow`. The accounts program reads
the caller's balance before checking the total. Checking the total first
could avoid a cold read on this path. The 14 malformed or value-bearing calls
each spend 100 gas on the transient read before rejecting.

## Workload

The accounts certificate covers deployment and conservation of supply on
finite direct histories after successful creation outside precompiles.
The extra compiler comparisons are differential tests. Each build starts
on the same fresh snapshot with identical accounts, constructor inputs,
calldata and values. No external calls or events are required.

* [Shares.sol](Shares.sol) and [Shares.lithe](Shares.lithe) use ordinary
  address mappings. Each checks the new supply for overflow on a join
  and the sender's funds before a withdrawal or transfer. Since supply
  equals the sum of all balances, these checks suffice on reachable states.
  The credit uses the balance after the debit, including self-transfers.
* `local` runs the sources as written. `guarded` uses
  [with_lock](../fixed_profile.py) to check a transient lock in every
  method and set and clear it around changes, as in the accounts package.
  No callback can occur during a transfer in any of the three sources.
* For each policy, solc legacy and viaIR and Solar gas and size run with
  budgets of 1, 200, 10,000 and 1,000,000. Lithe targets Prague. Every
  binary runs on the same Cancun VM. The pinned tools and compiler flags
  are in [toolchain.py](../toolchain.py).
* The runner checks ABI, selectors, argument and return types and
  mutability. A Python model derives the supply by summing balances.
  After deployment and every transaction it checks all five touched
  addresses and supply through both getters and raw storage, plus ETH
  balance, receipt status, output or empty revert, logs and nested calls.
  The accounts layout uses slot 1 and slots `2 + owner`. The references
  use slot 0 and keys `keccak256(word(owner) ++ word(1))`.
* The 40 calls include third-party transfers, emptying and refilling
  balances, a self-transfer of the maximum uint256, overdrafts including
  a self-transfer, both sender and supply overflow, trailing and truncated
  calldata, unknown and empty input, dirty addresses and value rejection.

## Reading the measurements

[summary.tsv](summary.tsv) chooses one build per compiler and policy
by successful deployment plus all calls, including 20 reverts.
[calls.tsv](calls.tsv) takes independent minima per transaction and
also includes a separate rejected deployment with value. Positive
differences mean the forecast build costs more. The `accounts` column
refers to this build and `accounts_default` to the control. Transaction
costs come from receipts including intrinsic gas and refunds. The
`accounts_transient` column uses an opcode trace at the same pre-state.
[measurements.json](measurements.json) records inputs, outcomes,
versions, hashes, transient gas and all settings. Identical reference
bytecode pairs within each policy share one execution.

Two probes are outside the gas totals. The accounts constructor rejects
an extra initcode byte. The references accept it. Under STATICCALL
the 16 successful updates instead produce static violations. The six
arithmetic failures also become static violations for accounts and
guarded solc and Lithe. Guarded Solar spends only 200 transient gas on
successful updates, compared with 300 for accounts, and reverts normally
on these failures, as do the local builds. The static probes use a
temporary caller wrapper solely in `debug_traceCall`.
