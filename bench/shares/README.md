# Shares on Cancun Anvil

Run from the repository root on x86-64 Linux with the repository Lean toolchain.

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=2 python3 bench/shares/measure.py --check --verify --expected-calls 100
```

The runner builds [Shares](../../examples/fixed/Shares.lean) twice with
`scripts/fem.py build SOURCE DIR --engine accounts`. Use trusted local
Lean sources only. Both builds include deployment and conservation
(the `--deploy --conserve` policy of `scripts/fixed_accounts.py` is
automatic in this profile). The runner checks for `Accounts.Conserved`
in the requested statement and `Accounts.Funded` in each certificate.
Both builds replay in the Lean kernel. The optional `--verify` also
rechecks both packages with `scripts/fem.py verify SOURCE DIR --engine accounts`
without providing dispatch hints.

The main comparison uses `--expected-calls 100`, the runner default.
This estimates 100 uniformly distributed selector hits when choosing a
dispatcher. The control has no forecast. Both execute the same 40 calls.
Use `--write` to regenerate the checked-in results or `--results DIR` to
store a separate run. For example, the following forecast weights selectors
according to the 26 well-formed calls in this history, including the six
arithmetic failures. This uses knowledge of the test inputs. The primary
comparison uses no weights.

```sh
LEAN_NUM_THREADS=2 python3 bench/shares/measure.py --write --results .work/shares-weighted \
  --expected-calls 26 --call-weight send=11 --call-weight joinPool=6 \
  --call-weight leavePool=5 --call-weight totalSupply=2 --call-weight balanceOf=2
```

When specifying weights, omitted methods have weight zero. Weights set
the relative frequencies. The expected call count sets the volume, even
when it differs from the sum of weights. Repeat the same arguments with
`--check` in place of `--write` to reproduce a custom run.

## Results

The 261-byte forecast build costs **109,912 gas to deploy**. It saves
13,792 on deployment versus the 325-byte default and spends 1,487 more
on the 40 calls. Both builds now check the total before reading the
caller's balance on a join. Compared with the previous uniform forecast
in commit `d2062532`, the new compiler saves 9,296 gas on deployment and
2,777 on calls, including 2,139 on `join_total_overflow` alone. All
40 inputs and the reference images and gas measurements stayed the same.

The full history costs **1,259,913 gas**, including deployment. The
forecast beats the best guarded solc build by 43,617 and guarded Lithe
by 8,946. Guarded Solar wins by 389. Its 1,993 extra deployment gas
is outweighed by savings of 31 on successful calls and 2,351 on reverts.
Without guards the best Solar and Lithe builds cost 11,857 and 5,283
less than the forecast. Unguarded solc costs 27,368 more.

The separate weighted run above costs **1,258,883 gas**, 641 less than
guarded Solar on this exact history. Moving `send` first saves 88 gas on
each send and adds 66 to each getter. Runtime size and deployment gas
stay the same. This result uses the observed mix and may not generalize
to other workloads.

The following table uses the uniform forecast and independent reference
minima for each transaction.

| Transaction | Forecast | Default | Guarded solc | Guarded Solar | Guarded Lithe |
|---|---:|---:|---:|---:|---:|
| Deployment | 109,912 | 123,704 | 149,815 | 111,905 | 118,963 |
| First totalSupply | 23,345 | 23,369 | 23,420 | 23,343 | 23,410 |
| First balanceOf | 23,780 | 23,782 | 23,967 | 23,837 | 23,904 |
| First joinPool | 65,897 | 65,877 | 65,988 | 65,834 | 65,924 |
| Partial leavePool | 31,713 | 31,671 | 31,889 | 31,656 | 31,778 |
| send to new recipient | 49,243 | 49,179 | 49,515 | 49,224 | 49,364 |
| Supply overflow | 23,675 | 23,655 | 23,712 | 23,552 | 23,638 |

Compared with the guarded references, the forecast wins all 20 successful
calls against solc and Lithe, and both `balanceOf` calls against Solar.
Each successful `send` costs 19 more than guarded Solar and 64 more
than default dispatch. The 14 malformed or value-bearing calls each
spend 100 gas reading the transient lock before rejecting.

## Workload

The accounts certificate covers deployment and conservation of supply on
finite direct histories after successful creation outside precompiles.
The compiler uses conservation to check overflow only on total supply
when minting and underflow only on the sender's balance when withdrawing
or transferring. After a debit, the remaining sum bounds the recipient's
balance, even on a self-transfer. The contract allows anyone to mint
shares. Conservation does not imply
an authorization policy.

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
