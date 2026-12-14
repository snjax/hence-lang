# Automatic layouts and bounded integer division

From the repository root on Linux x86-64 with the project Lean toolchain, run

```sh
python3 bench/toolchain.py
python3 bench/auto_affine.py --check
```

The first command installs pinned tools under `.work/bench`. Use `--write` in
place of `--check` to refresh the snapshots. Use `--offline` to check the
recorded compiler labels, source hashes, scenario, totals and both TSVs
against `receipts.json` without rebuilding. Only a full replay independently
checks bytecode and transaction measurements.

## Reading the tables

* `summary.tsv` reports the best **single image per compiler and layout**,
  minimizing one deployment plus every transaction in the given order.
  A tie favors smaller runtime. Each of Batches, Tranches and Sharing has
  25 calls. Rate has 22. The extra rejected deployment with value is
  separate. Costs are transaction receipt gas including intrinsic gas.
* `calls.tsv` takes the minimum separately for each transaction over all
  configurations and reference layouts. These minima can use different
  images. Positive `auto_minus_*` means the generated program cost more.
* `receipts.json` retains all compiler labels, source and image hashes,
  expected inputs, outputs and states, and the measured gas. Equal creation
  and runtime byte strings share a replay after each ABI has been checked.

## Comparison boundaries

The candidate comes from the normal auto planner and workload selector.
The checker independently certifies the default image and the selected
image if different. The workload used to tune is also the workload measured.
External references are generated in `bench/auto_affine.py` with explicit
caps and unchecked arithmetic inside the caps. The benchmark checks selectors,
argument and result types, mutability, response bytes, transaction success,
empty logs, balance, storage decoding and every getter after each transaction.
The two senders alternate. Zero-value calls get a separate static probe.
The histories include exact caps, over-cap attempts, maximum input, tails,
short inputs, unknown selectors, empty data and nonpayable rejections.
The reference contracts have differential tests and no Lean certificates.

Anvil 1.4.4 runs Cancun. solc 0.9.0 uses via-IR and legacy, Solar 0.3.1
uses gas and size, each with runs 1, 200, 10000 and 1000000. Lithe 0.7.0
targets Prague, with the paths here executed on the same Cancun VM.
All 17 settings apply to each of seven reference layouts, 119 builds total.

The first three contracts each admit a single stored total. The references
use division and remainder directly. Rate starts with one unit, checks both
accumulators against 2^112 − 1, and returns floor(budget / units).

| Rate layout | Storage |
| --- | --- |
| stored | budget, units, price in three words |
| derived | budget and units in two words, price calculated on read |
| packed | budget in the low 112 bits, units above it |
| biased | same packing with units − 1 in the high field, so initialization costs no nonzero store |

The current Rate candidate uses two words. Its read pays for the second
slot. The packed references expose the remaining savings for this workload.
The four layouts describe separate deployments. Changing a live layout
requires a migration proof.

## Effect of compiling remainders as MOD

The previous revision of `summary.tsv` already used physical-slot reuse and
derived quotients. Replacing a remainder or divisibility calculation with
`MOD` saved five runtime bytes and 1,080 deployment gas on all three
constant-divisor examples. Reference images and workloads stayed the same.

| Contract | Runtime bytes | Deploy | Previous total | Current total | Best reference total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Batches | 89 | 72,477 | 667,803 | 666,672 | 667,158 |
| Tranches | 89 | 72,477 | 667,803 | 666,672 | 667,444 |
| Sharing | 97 | 74,211 | 666,889 | 665,656 | 666,299 |
| Rate | 101 | 97,273 | 661,501 | 661,501 | 615,007 |

Solar gas/1 has the lowest reference total for each history. Comparing
individual transactions to their separate minima gives a different result.
Of 35 successful calls across Batches, Tranches and Sharing, 12 getters
cost 12–16 gas more than the minimum. Of 40 rejections, 21 cost 11–69
more. Rate costs 4,304 less over this history than the cheapest two-word
reference (Lithe) and 46,494 more than the best one-word reference
(Solar, biased). All nine successful Rate calls cost more than the
per-call minima across layouts.

Run `python3 scripts/test_affine_ranges.py --gas --linked` to exercise the
ordinary and pinned layouts, swapped factors, merged checks in both orders
and independent rejection of modified bytecode.
