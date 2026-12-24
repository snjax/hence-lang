# Portfolio with a live counter and ERC-20

On x86-64 Linux, use the project Lean toolchain and run from the repository root

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=2 python3 bench/portfolio.py --check
LEAN_NUM_THREADS=2 python3 bench/portfolio_weights.py --check
```

The [runner](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/portfolio.py) builds [Portfolio](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Portfolio.lean)
and [Count](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Count.lean) with
`hence.py build --engine fixed --trust native`. To verify an existing native Portfolio
build instead, append `--package .work/Portfolio`. Count is always rebuilt.
The [weighted replay](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/portfolio_weights.py) builds with selector counts
and independently verifies the new package without passing those counts.
Use `--write` in place of `--check` in the same order to regenerate both runs.
The archived [shared-helper measurements](legacy/measurements.json) came from
`7de4bb60`. Run the first check at that revision to reproduce them. Neither
command here overwrites that archive.

## Gas on Cancun

[summary.tsv](summary.tsv) selects **one build per compiler** by client deployment
plus 23 client transactions. Receipt gas includes calldata and refunds. Each
history has six successful deposits, three reads per service and eleven reverts.

| Setting | Runtime bytes | Deploy | Successful calls | Reverts | All calls | Deploy + calls |
|---|---:|---:|---:|---:|---:|---:|
| Fixed, shared helper (archive) | 201 | 142,461 | 453,070 | 258,940 | 712,010 | 854,471 |
| Fixed, default | 187 | 139,417 | 452,740 | 258,940 | 711,680 | 851,097 |
| Fixed, selector weights | 187 | 139,417 | 452,608 | 258,764 | 711,372 | 850,789 |
| solc via IR, 1 run | 309 | 167,847 | 454,054 | 258,434 | 712,488 | 880,335 |
| Solar size, 1 run | 204 | 143,563 | 453,259 | 258,119 | 711,378 | 854,941 |
| Lithe | 286 | 161,063 | 454,354 | 257,880 | 712,234 | 873,297 |

Against Solar size, default Fixed saves 4,146 on deployment and 519 on
successful calls, then spends 821 more on reverts. The net saving is **3,844
gas**, or **4,152** with [weights](weighted/summary.tsv). For calls alone,
Solar gas at 10,000 runs does best with 711,339 gas, 341 below default Fixed
and 33 below weighted Fixed.

[calls.tsv](calls.tsv) takes the minimum **separately for each transaction**.
Those minima can come from different builds.

| Transaction | Fixed default | Fixed weighted | solc | Solar | Lithe |
|---|---:|---:|---:|---:|---:|
| First nonzero deposit | 83,008 | 82,964 | 83,104 | 83,078 | 83,106 |
| Repeat amount | 46,008 | 45,964 | 46,104 | 46,078 | 46,106 |
| Read counter | 28,265 | 28,287 | 28,361 | 28,276 | 28,433 |
| Read token balance | 28,294 | 28,316 | 28,384 | 28,303 | 28,468 |
| Insufficient allowance | 28,815 | 28,771 | 28,911 | 28,881 | 28,811 |
| Deposit with ETH | 21,430 | 21,386 | 21,247 | 21,224 | 21,235 |

The client accounts for the difference in read costs. The runner requires
identical gas inside each real child frame, including 2,280 for `count()` and
2,273 for `balanceOf(address)`. [measurements.json](measurements.json) also
records gas before the first `SLOAD` or `TSTORE`, including the lock check,
dispatch and any request preparation up to that point. For `index()` and
`cash()` these prefixes cost 189 and 223 in default Fixed versus 177 and 200 in
Solar. The default compiler now inlines both STATICCALLs and returns the output
word in place. This cuts 50 and 48 gas per successful read respectively
against the old helper, beating Solar by 11 and 9. Default Fixed saves 70
on every successful deposit. It spends 4 more than Lithe when
the token rejects a transfer. On all eight malformed, unknown or nonpayable
inputs, Fixed pays 100 for an early `TLOAD` that the references avoid.

Compared with the 193-byte builds at `3545584c`, using `MSIZE` to append
fresh argument words and retaining a deposit operand on the stack saves
1,314 gas at deployment, 6 on each successful deposit and 1 on each
successful `cash()`. All 11 reverts cost the same as before.

## Selector weights

The weighted run uses exactly the original 23 client attempts as its forecast.
This measures tuning for a known workload. It does not estimate how well
the forecast will transfer to new traffic. The driver extracts the selector
from the first four bytes of each payload, padding short inputs on the right
with zeros as CALLDATALOAD does. It counts the short deposit and three
value-bearing calls as known selectors. The build adds these arguments

```sh
--call-weight deposit=11 --call-weight index=4 --call-weight cash=4 \
--call-weight 0x00000000=1 --call-weight 0x2986c000=1 \
--call-weight 0x961be300=1 --call-weight 0xffffffff=1
```

Moving `deposit` from third to first saves 44 gas for each of its 11
attempts. The eight read attempts each cost 22 more, with no change for the
four misses. The net saving is **308 gas** relative to default Fixed.
[Weighted per-transaction receipts](weighted/calls.tsv) show the tradeoff.
The two complete reads now cost 11 and 14 more than Solar respectively.
The estimate for inlining assumes that recognized reads complete, so a
recognized selector that rejects ETH may overstate the expected savings.
The reported figures use actual receipts including all refusals.

Both commands run all 17 compiler settings. The weighted replay checks that
the [archived](legacy/summary.tsv), default and weighted runs have identical
calls, effects, peer gas, reference prices and trust assumptions.
[Weighted measurements](weighted/measurements.json) record the client and
bind the two full reports by hash.

## Controls and scope

* All candidates start at the same Anvil snapshot after deploying Count and the
  [token](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/token.creation.hex) with real CREATEs. These common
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
  test](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_fixed_roles.py) is outside this benchmark.
  These runs compare concrete histories. They leave universal equivalence,
  huge return data and behavior at low gas untested.
