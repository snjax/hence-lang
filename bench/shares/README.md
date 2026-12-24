# Shares on Cancun Anvil

> **A record of the compilers before [Core](../../design/Core.md).** They are no longer in this repository. The programs and sources that this page names are those of [0.1.0-alpha.3](https://github.com/snjax/hence-lang/tree/v0.1.0-alpha.3). The present comparison is in the [gas guide](../../docs/gas.md).

Run from the repository root on x86-64 Linux with the repository Lean toolchain.

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=2 python3 bench/shares/measure.py --check --verify --expected-calls 100
```

The runner builds [Shares](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Shares.lean) twice with
`scripts/hence_alpha.py build SOURCE DIR --engine accounts`. Use trusted local
Lean sources only. Both builds include deployment and conservation
(the `--deploy --conserve` policy of `scripts/fixed_accounts.py` is
automatic in this profile). The runner checks for `Accounts.Conserved`
in the requested statement and `Accounts.Funded` in each certificate.
Both builds replay in the Lean kernel. The optional `--verify` also
rechecks both packages with `scripts/hence_alpha.py verify SOURCE DIR --engine accounts`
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
  --verify --expected-calls 26 --call-weight send=11 --call-weight joinPool=6 \
  --call-weight leavePool=5 --call-weight totalSupply=2 --call-weight balanceOf=2
```

When specifying weights, omitted methods have weight zero. Weights set
the relative frequencies. The expected call count sets the volume, even
when it differs from the sum of weights. Repeat the same arguments with
`--check` in place of `--write` to reproduce a custom run.

## Results

The 249-byte uniform forecast build costs **107,288 gas to deploy**
and **1,255,624 gas including 40 calls**. It saves 13,816 on deployment
versus the 313-byte default and spends 1,487 more on calls. Compared
with the previous forecast in commit `d5589f2e`, replacing the local lock
with a static probe saves 12 bytes, 2,624 deployment gas and 1,665 call
gas. The 40 inputs, all 34 existing reference settings and their gas
measurements stayed the same.

The closest comparison is the new `probe` policy. It matches transient
opcode costs on valid inputs and the static exceptions on all tested
updates. The following numbers use **one build per compiler and policy**
for deployment and the entire history. Each delta is forecast gas minus
reference gas, so negative means the forecast is cheaper.

| Policy | solc | Solar | Lithe |
|---|---:|---:|---:|
| Local static probe | −45,066 | −5,172 | −9,268 |
| Set and clear lock in source | −47,906 | −3,900 | −13,235 |
| No transient checks | −31,657 | +7,568 | +994 |

Against probe Solar the forecast saves 5,265 gas on deployment and
1,628 on successful calls. Reverts cost 1,721 more, including 1,400
gas for 14 entry checks before ABI or value rejection. Probe Solar
thus costs 93 less on calls alone.

The forecast costs 0.61% more than the best Solar build without transient
checks and 0.08% more than unguarded Lithe over the whole history.
Those builds differ in static failure behavior. Traces show 6,200 gas in
`TLOAD` and `TSTORE` for accounts, 4,800 for each probe reference and
zero for local builds. These are raw opcode costs. The receipt deltas
also reflect dispatch, storage layout, surrounding instructions and
refunds.

The following table uses the uniform forecast and independent minima
for each transaction under the probe policy.

| Transaction | Forecast | Default | Probe solc | Probe Solar | Probe Lithe |
|---|---:|---:|---:|---:|---:|
| Deployment | 107,288 | 121,104 | 148,555 | 112,553 | 116,789 |
| First totalSupply | 23,345 | 23,369 | 23,420 | 23,343 | 23,410 |
| First balanceOf | 23,780 | 23,782 | 23,967 | 23,837 | 23,904 |
| First joinPool | 65,792 | 65,772 | 65,888 | 65,834 | 65,817 |
| Partial leavePool | 31,608 | 31,566 | 31,789 | 31,656 | 31,672 |
| send to new recipient | 49,138 | 49,074 | 49,415 | 49,224 | 49,246 |
| Supply overflow | 23,674 | 23,654 | 23,712 | 23,656 | 23,637 |

The forecast wins all 20 successful calls against probe solc and Lithe
and 18 against probe Solar. Both `totalSupply` calls cost two gas more
than Solar. Solar and Lithe also beat the forecast on both overflow
cases and on all 14 invalid inputs.

The separate weighted forecast above costs **1,254,594 gas** on this
history. It saves 1,030 gas on calls with the same size and deployment
cost. That puts it 36 below unguarded Lithe and 6,538 above unguarded
Solar. This result uses the observed mix of methods.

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
* Both accounts images read transient slot zero with `TLOAD` at entry,
  before decoding calldata or checking value. They reject a nonzero
  lock. Each local update then writes zero to that slot with `TSTORE`
  after ABI checks and before arithmetic checks. This makes the update
  fail in a static context even when its arithmetic would fail. There is
  no external call or callback in Shares, so the update can stop without
  setting and clearing a lock around its body.
* The closest reference policy is `probe`. Each accepted method checks
  the transient lock and each update writes zero before arithmetic checks.
  The reference compilers place the check after ABI decoding, saving the
  100 gas for `TLOAD` on each malformed or value-bearing call. The runner
  checks transient opcode costs and static failures for every probe image.
* The two other policies keep the historical controls. `local` runs
  the sources as written with no transient operations. `guarded` uses
  [with_lock](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/fixed_profile.py) to check the lock in every method
  and surround updates with writes of one and zero. [measure.py](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/shares/measure.py)
  derives the probe sources from those same guarded sources.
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

Two checks are outside the gas totals. The accounts constructor rejects
an extra initcode byte. The references accept it. Under `STATICCALL`,
all builds raise a static violation on the 16 otherwise successful
updates. The six arithmetic failures also raise a static violation in
accounts, every probe build and guarded solc and Lithe. Guarded Solar
uses only 200 transient gas on successful updates and reverts normally
on arithmetic failures, as do the local builds. The static calls use a
temporary caller wrapper solely in `debug_traceCall`.
