# Schedule with a read-heavy forecast

Run `python3 bench/toolchain.py` and then
`LEAN_NUM_THREADS=2 python3 -B bench/schedule.py --check --forecast`.
The [history, observations and control cases](../schedule/README.md) are
the same for all builds. The two Fixed packages differ in the compiler's
call forecast. Both were replayed with Lean native enabled and recorded
zero additional native facts. Measurements use Anvil 1.4.4 on Cancun.

| Variant | Runtime bytes | Deployment gas | Gas for 18 calls | Combined gas |
| --- | ---: | ---: | ---: | ---: |
| Fixed default | 400 | 206,722 | 587,753 | 794,475 |
| Fixed `--call-weight current=1200` | 384 | 203,260 | 574,832 | 778,092 |
| Guarded Solar gas/1 | 402 | 207,553 | 580,742 | 788,295 |
| Guarded Lithe Prague | 423 | 212,077 | 581,735 | 793,812 |
| Guarded solc viaIR/1 | 567 | 244,042 | 584,066 | 828,108 |

The forecast changes code selection only. The benchmark still includes
six reads of `current`. Three read a completed interval, including the
exact deadline. They each use two SLOADs and cost 25,481 gas, down from
four loads and 29,720 gas. Each of the three active reads costs 10 extra
gas. All five successful updates cost less than the default build.
The earlier deadline check makes `schedule.tooSoon` cost 34 extra gas.
Rejecting a zero or excessive rate saves 43 or 71 gas respectively. The rejected deployment and overflow
controls are excluded from totals.

Fixed rejects invalid input before loading the owner. With owner checks
first in the reference builds, profiled Fixed saves 4,293 gas on deployment
and 5,910 on calls against guarded Solar. The combined difference is 10,203.
Against guarded Lithe it saves 8,817 on deployment and 6,903 on calls.
Each row uses one build throughout.

[With input checks first in all builds](../schedule-inputs-first/README.md),
profiled Fixed saves 3,901 gas overall against guarded Solar. Its 18 calls
cost 392 more. Solar without the guard saves 3,015 overall. Both experiments
use the same history and the same two Fixed images.

See [summary.tsv](summary.tsv) for selected builds, [calls.tsv](calls.tsv)
for per-call minima and [measurements.json](measurements.json) for settings,
hashes and traces. Columns starting with `fixed_minus_` use the default
build as their first operand. The profiled build is `fixed_forecast` in
the per-call table.
