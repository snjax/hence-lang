# MeasuredMarket across compilers

Fixed has the cheapest deployment and the lowest combined cost in this
ten-call history. Solar saves **345 gas on the calls**, including **40 on
each successful sellX and 18 on each successful sellY**. Fixed saves 9,261
on deployment, leaving an advantage of 8,916 for the whole history.

Each row uses a single build with the lowest deployment plus call total
for that compiler. Gas comes from mined Cancun receipts.

| Compiler and build | Runtime bytes | Deploy | 4 successes | 6 reverts | 10 calls | Deploy + calls |
|---|---:|---:|---:|---:|---:|---:|
| Fixed default, v00 | 357 | 176,257 | 240,982 | 232,582 | 473,564 | 649,821 |
| solc viaIR, 1 run, eager, v01 | 510 | 211,167 | 241,602 | 235,291 | 476,893 | 688,060 |
| Solar gas, 1 run, slots, v19 | 398 | 185,518 | 240,866 | 232,353 | 473,219 | 658,737 |
| Lithe Prague, lazy, v16 | 698 | 250,173 | 243,238 | 234,047 | 477,285 | 727,458 |

[All settings](settings.tsv) map to [individual receipts](gas.tsv). The
[per-compiler minima](minima.tsv) pick each metric independently. Every
aggregate comes from one build. For example, the cheapest solc calls cost
474,268 with v21, whose deployment costs 271,972. Fixed wins against all
three on empty reserves and insufficient allowance. It trails all three
on the rejected private selector.

## Where the difference comes from

[Phase costs](phases.tsv) split successful execution just after acquiring
the transient lock, then after each of five interactions, and at exit.
They use a pre-transaction opcode trace and subtract the gas spent inside
each token from the mined transaction's call trace. The market pays for
memory and CALL overhead. Both successes per direction give the same
phase vector for a given build.

From the return of the final balance read through the payout CALL,
Fixed spends 528 gas and Solar v19 spends 411. Fixed saves 57 on sellX
or 79 on sellY before this interval and another 20 on exit. This points
to checked arithmetic as a candidate for optimization. In particular,
[the generic multiplication check](../../../backend/checked.py) reconstructs
a factor by division even for constants. A compiler could specialize the
overflow checks for known nonzero constants and use a proven positive
denominator to simplify the final division. The 117 gas difference also
includes stack management and transfer encoding.

## Comparison and limits

The [Fixed source](../../../examples/fixed/MeasuredMarket.lean) and the
[Solidity](../../fixed_profile/MeasuredMarket.sol) and
[Lithe](../../fixed_profile/MeasuredMarket.lithe) references share the
same two nonpayable functions without return values and a nonpayable
two-address constructor. The runner checks ABI types, mutability and
selectors. All reject dirty addresses, short constructor arguments and
value. **Only Fixed rejects an extra byte after the constructor arguments.**
Every measured CREATE uses exactly 64 argument bytes, charged in gas and
excluded from the reported init size. All accept a tested suffix on
function calldata and reject short and payable calls.

* The runner tests two source forms with both languages. Eager passes
  both addresses into the shared function. Lazy passes a direction flag
  and loads the second address after the first balance check. A third
  Solidity form passes two storage slot numbers through assembly and
  loads each address at first use, as Fixed does. Omitting this form would
  make the lowest Solar call total 473,810, reversing the ranking.
* solc 0.9.0 uses legacy and viaIR with metadata disabled. Solar 0.3.1
  uses gas and size optimization. Both target Cancun at 1, 200, 10,000
  and 1,000,000 runs. Lithe 0.7.0 targets Prague. Both Lithe images ran
  the full suite on Cancun. The 51 settings including Fixed produce
  22 distinct creation/runtime pairs.
* Each pair starts on a fresh Anvil 1.4.4 Cancun chain. Two identical
  [ERC-20 deployments](../../../backend/token.creation.hex) precede the
  market. The [common driver](../../../scripts/test_fixed_measured_market.py)
  checks the private selector and empty reserve before funding with 1,000
  and 2,000 units and approving 500 of each. It searches for each maximum
  payout independently. It compares exact child calldata, replies, logs,
  reserves and allowances after settlement or rollback. The runner checks
  identical transaction inputs apart from market initcode, statuses,
  addresses, logs, token execution costs and setup costs. Totals exclude
  token deployment, funding and approvals. Mined gas includes calldata and
  refunds, including 4,800 on each of the two final allowance clearances.
* Execution reads both balances via STATICCALL, pulls the input via CALL,
  rereads the input balance via STATICCALL and pays via CALL. Each reply
  must be exactly 32 bytes and both writes must acknowledge with 1.
  The trace checks a transient lock read, acquisition before the first
  interaction and release on success. The references use explicit checks
  to preserve empty revert data, including arithmetic failure.
* The credit is the observed increase in the input balance. With
  `net = 997 * credit`, the payout is
  `floor(net * reserve / (1000 * first + net))`. The initial input
  balance must be positive and the final one at least as large. Products
  and sums must fit uint256. The payout must be positive and meet the
  requested minimum.
* After timing, 40 extra sellX traces per image use fresh test peers.
  These include a credit of 90 on a nominal 100, falling balances,
  overflow and near-limit cases, a minimum failure, a peer revert or
  incorrect reply length at each position, and write replies 0 or 2.
  Each interaction makes a nested sellY that must revert with empty
  data and have no children. The runner checks that transfer markers
  roll back on failure. A separate static call checks the write guard.

The Fixed package checks `FormalEVM.Request.delivered` under native trust
with six `native_decide` obligations. Its ABI-only scope assumes
`Coverage.SupportedSeries` for peer execution. The concrete histories
provide differential evidence on the tested inputs. They do not establish
equivalence for arbitrary peers, very low gas budgets or other forks.
[Inputs](inputs.json) record tool versions, hashes, constructor differences,
child gas, trust and observations.

## Reproduction

Use this benchmark checkout with engine revision
`45952c721b254ff0976f7088da54ea9d060dd31d` and the shared driver from
`6baf43552eaf8f1ddfceaf1af0c2f15f8a8b9169`. From the repository root,
install the pinned tools and run the build and comparison.

```sh
export LEAN_NUM_THREADS=2
python3 bench/toolchain.py
python3 bench/measured_compilers.py --check
```

To recheck a saved Fixed package, use the following commands. Replace
`--check` with `--write` to regenerate the five output files.

```sh
python3 scripts/fem.py build examples/fixed/MeasuredMarket.lean .work/MeasuredMarket --engine fixed --trust native
python3 bench/measured_compilers.py --package .work/MeasuredMarket --check
```
