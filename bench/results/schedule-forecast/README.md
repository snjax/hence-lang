# Schedule with a read-heavy forecast

Run `python3 bench/toolchain.py` and then
`LEAN_NUM_THREADS=2 python3 -B bench/schedule.py --check --forecast`.
The [history, observations and control cases](../schedule/README.md) are
the same for all builds. The two Fixed packages differ in the compiler's
call forecast. Both were replayed with Lean native enabled and recorded
zero additional native facts. Measurements use Anvil 1.4.4 on Cancun.

| Variant | Runtime bytes | Deployment gas | Gas for 18 calls | Combined gas |
| --- | ---: | ---: | ---: | ---: |
| Fixed default | 409 | 208,668 | 594,538 | 803,206 |
| Fixed `--call-weight current=1200` | 396 | 205,858 | 581,764 | 787,622 |
| Guarded Solar gas/1 | 402 | 207,553 | 580,742 | 788,295 |
| Guarded Lithe Prague | 423 | 212,077 | 581,735 | 793,812 |
| Guarded solc viaIR/1 | 567 | 244,042 | 584,066 | 828,108 |

The forecast changes code selection only. The benchmark still includes
six reads of `current`. Three read a completed interval, including the
exact deadline. They each use two SLOADs and cost 25,481 gas, down from
four loads and 29,720 gas. Each of the three active reads costs 10 extra
gas. All five successful updates cost less than the default build.
`schedule.zero` costs 3 extra gas. The rejected deployment and overflow
controls are excluded from totals.

The deployment saving covers a 1,022 gas deficit on calls against guarded
Solar and a 29 gas deficit against guarded Lithe. Without the transient
guard Solar and Lithe achieve lower combined totals at 781,169 and 782,586.
These totals apply to this history only. Each row uses one build throughout.

See [summary.tsv](summary.tsv) for selected builds, [calls.tsv](calls.tsv)
for per-call minima and [measurements.json](measurements.json) for settings,
hashes and traces. Columns starting with `fixed_minus_` use the default
build as their first operand. The profiled build is `fixed_forecast` in
the per-call table.
