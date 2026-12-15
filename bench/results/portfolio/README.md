# Portfolio with a live counter and ERC-20

On x86-64 Linux, use the project Lean toolchain and run from the repository root

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=2 python3 bench/portfolio.py --check
```

The [runner](../../portfolio.py) builds [Portfolio](../../../examples/fixed/Portfolio.lean)
and [Count](../../../examples/fixed/Count.lean) with
`fem.py build --engine fixed --trust native`. To verify an existing native Portfolio
build instead, append `--package .work/Portfolio`. Count is always rebuilt.
Use `--write` in place of `--check` to regenerate just this series.

## Gas on Cancun

[summary.tsv](summary.tsv) selects **one build per compiler** by client deployment
plus 23 client transactions. Receipt gas includes calldata and refunds. Each
history has six successful deposits, three reads per service and eleven reverts.

| Setting | Runtime bytes | Deploy | Successful calls | Reverts | All calls | Deploy + calls |
|---|---:|---:|---:|---:|---:|---:|
| Fixed | 201 | 142,461 | 453,070 | 258,940 | 712,010 | 854,471 |
| solc via IR, 1 run | 309 | 167,847 | 454,054 | 258,434 | 712,488 | 880,335 |
| Solar size, 1 run | 204 | 143,563 | 453,259 | 258,119 | 711,378 | 854,941 |
| Lithe | 286 | 161,063 | 454,354 | 257,880 | 712,234 | 873,297 |

Against Solar size, Fixed saves 1,102 on deployment and 189 on successful calls,
then spends 821 more on reverts. The net saving is **470 gas**. For calls alone,
Solar gas at 10,000 runs does best with 711,339 gas, 671 below Fixed.

[calls.tsv](calls.tsv) takes the minimum **separately for each transaction**.
Those minima can come from different builds.

| Transaction | Fixed | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| First nonzero deposit | 83,014 | 83,104 | 83,078 | 83,106 |
| Repeat amount | 46,014 | 46,104 | 46,078 | 46,106 |
| Read counter | 28,315 | 28,361 | 28,276 | 28,433 |
| Read token balance | 28,342 | 28,384 | 28,303 | 28,468 |
| Insufficient allowance | 28,815 | 28,911 | 28,881 | 28,811 |
| Deposit with ETH | 21,430 | 21,247 | 21,224 | 21,235 |

The client accounts for the difference in read costs. The runner requires
identical gas inside each real child frame, including 2,280 for `count()` and
2,273 for `balanceOf(address)`. [measurements.json](measurements.json) also
records gas before the first `SLOAD` or `TSTORE`, including the lock check,
dispatch and any request preparation up to that point. For `index()` and
`cash()` these prefixes cost 193 and 227 in Fixed versus 177 and 200 in Solar.
Both complete reads cost 39 more in Fixed than the lowest Solar result.
Fixed saves 64 on every successful deposit. It spends 4 more than Lithe when
the token rejects a transfer. On all eight malformed, unknown or nonpayable
inputs, Fixed pays 100 for an early `TLOAD` that the references avoid.

## Controls and scope

* All candidates start at the same Anvil snapshot after deploying Count and the
  [token](../../../backend/token.creation.hex) with real CREATEs. These common
  deployments cost 70,324 and 231,713 gas respectively. The client gets the
  same two constructor addresses in the same order. Setup, approvals, counter
  increments, rejected deployments and test doubles are outside the score.
  The counter moves from 0 to 42 to 49. Token holdings move independently from
  0 to 13 to 44, with the last deposit amount ultimately reset to zero.
* The runner checks constructor and method ABI, return values, revert bytes,
  typed inner errors, child targets, calldata, CALL versus STATICCALL, events,
  storage, balances and allowances. It exercises unlimited approval, trailing
  calldata, all truncated deposit prefixes, value and unknown selectors.
  Dirty addresses, value and short constructor data are rejected. One extra
  constructor byte is rejected by Fixed and accepted by the references. This
  difference is recorded separately and untimed.
* A transient lock protects reads during deposits. Each successful deposit
  acquires the lock before the external call, stores the amount after a true
  acknowledgement and releases the lock. An untimed static probe overrides
  only the caller in a debug trace and checks failure before the token call.
  An unscored relay checks two deposits within one transaction and atomic
  rollback when the second fails.
* Unscored callback controls replace one peer at a time. A token attempts both
  reads and a write during a deposit. All three must fail. A nested unlocked
  read in each direction must reach the other real service. Tests cover 0, 31,
  32, 33 and 64 bytes, a reverted reply, and noncanonical booleans. Reads
  require a successful word. Deposits require exactly one word equal to one.
  A refused acknowledgement rolls back the peer's write and event.
* [Solidity](../../fixed_profile/Portfolio.sol) uses assembly for exact call
  payloads and return checks. The eight solc and eight Solar configurations
  target Cancun. [Lithe](../../fixed_profile/Portfolio.lithe) uses raw responses
  from static and deferred calls and targets Prague. All run on Cancun Anvil.
  Identical creation and runtime byte pairs share a measurement. Tool versions,
  source hashes, code hashes, assumptions and individual results are in the JSON.
* Portfolio uses eight additional `native_decide` facts and Count uses seven.
  The Portfolio package's ABI-only profile requires `Coverage.SupportedSeries`
  and reports `Timed.TotalWithPeers`. The separate [joint role certificate
  test](../../../scripts/test_fixed_roles.py) is outside this benchmark.
  These runs compare concrete histories. They leave universal equivalence,
  huge return data and behavior at low gas untested.
