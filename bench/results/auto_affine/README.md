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

The benchmark uses the auto planner and workload selector. For Rate it
runs both the ordinary and `--pack` searches. Within each search, the
checker independently certifies the default image and the selected image
if different. The auto column in `calls.tsv` uses one image throughout
the scenario, minimizing total gas with smaller runtime as a tie-breaker.
The workload used to tune is also the workload measured.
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

The ordinary auto image uses two words for Rate. With
[`--pack`](../../../examples/auto/packing.md), the planner selects one
word, including the bias of one for units. For every transaction the
benchmark decodes the physical word independently by division and
remainder, checks both logical fields and checks the derived rate.
The layouts describe separate deployments. The compatible upgrade path
preserves the existing slot, field widths and bias. Migrating a live
two-word layout to one word would need a separate migration proof.

## Effect of remainder folding and packing

The baseline at `5d7272a` used physical-slot reuse and derived quotients.
Replacing a remainder or divisibility calculation with
`MOD` saved five runtime bytes and 1,080 deployment gas on all three
constant-divisor examples (`b2b4ba4`). Rate has a variable divisor. Its
previous total is the ordinary auto image at `b2b4ba4`, also rechecked
here. Reference images and workloads stayed the same.

| Contract | Runtime bytes | Deploy | Previous total | Current total | Best reference total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Batches | 89 | 72,477 | 667,803 | 666,672 | 667,158 |
| Tranches | 89 | 72,477 | 667,803 | 666,672 | 667,444 |
| Sharing | 97 | 74,211 | 666,889 | 665,656 | 666,299 |
| Rate | 104 | 75,735 | 661,501 | 611,078 | 615,007 |

Solar gas/1 has the lowest reference total for each history. Comparing
individual transactions to their separate minima gives a different result.
Of 35 successful calls across Batches, Tranches and Sharing, 12 getters
cost 12–16 gas more than the minimum. Of 40 rejections, 21 cost 11–69
more.

### Rate

Packing costs three additional runtime bytes and saves 21,538 deployment
gas and 50,423 gas across deployment and the 22 calls. Against the lowest
cost single reference (Solar gas/1, biased) the packed auto image saves
3,830 on deployment, 8 on each of three reads and 14 on each of six
successful writes. Two nonpayable failures cost 47 more each. The net
saving is 3,929 gas.

Taking minima separately across reference layouts, all three getters cost
26 more than reading a stored price. The first nonzero write costs 17,092
more than updating an already nonzero packed slot. The biased layout
postpones that initialization cost until the first update. Each of the
other five writes costs 8 less than the minimum. Eight of 13 failed calls
cost 23–47 more. These figures depend on the storage history and the ratio
of reads, writes and failures.

Run `python3 scripts/test_affine_ranges.py --gas --linked` to exercise the
ordinary and pinned layouts, swapped factors, merged checks in both orders
and independent rejection of modified bytecode.

Run `python3 scripts/test_auto_packing.py --gas --linked` to check field
boundaries and a compatible upgrade that reorders fields and adds a slot.
The test also changes a shift in the runtime and the creation suffix and
regenerates proof inputs. It requires a proof failure in Lean.
