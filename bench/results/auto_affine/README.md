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
[`--pack`](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/auto/packing.md), the planner selects one
word, including the bias of one for units. For every transaction the
benchmark decodes the physical word independently by division and
remainder, checks both logical fields and checks the derived rate.
The layouts describe separate deployments. The compatible upgrade path
preserves the existing slot, field widths and bias. Migrating a live
two-word layout to one word would need a separate migration proof.

## Cost of rejecting oversized inputs before loading storage

The default images already fold constant divisibility checks into `MOD`.
With an explicit workload, the planner also tries a `preflight` variant
of the best image. It checks the constant ceiling on the argument before
the first cold read. Sharing also checks divisibility before the read.

For a bound such as `x <= cap - held`, the compiler can compute
`held + x` once, check it against `cap` and store that same sum. The
entry invariant has to imply `held <= cap`. The earlier argument check
and the entry bounds must imply that even a rejected sum fits one word.
The planner compares the resulting instruction costs and byte lengths,
and Lean checks the emitted code against the original subtraction.
For a bound of `2^n − 1` it can compare both the argument and the sum
by checking the bits above the low `n` bits with `SHR`. With separate
storage words this saves 13 runtime bytes and 2,814 deployment gas on
Rate. The packed version already uses the mask to decode the fields.

The two auto totals below use the same layout and calls. Both Rate totals
use the biased packed layout.

| Contract | Selected runtime bytes | Selected deploy | Default total | Selected total | Best reference total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Batches | 95 | 73,773 | 666,672 | 665,994 | 667,158 |
| Tranches | 95 | 73,773 | 666,672 | 665,994 | 667,444 |
| Sharing | 103 | 75,507 | 665,656 | 660,727 | 666,299 |
| Rate | 116 | 78,329 | 611,078 | 607,600 | 615,007 |

The reference column uses Solar gas/1, the cheapest single image on each
history. The following deltas compare the same pairs stage by stage.
A positive delta means the selected auto image costs more gas.

| Contract | Deploy | Successful calls | Rejected calls | Total |
| --- | ---: | ---: | ---: | ---: |
| Batches | +788 | −21 | −1,931 | −1,164 |
| Tranches | +800 | −147 | −2,103 | −1,450 |
| Sharing | +788 | −79 | −6,281 | −5,572 |
| Rate | −1,236 | +114 | −6,285 | −7,407 |

Compared with default auto, the extra check raises the cost of a successful
write by 16 gas on the first three contracts and by 37 on Rate. Reads cost
the same. On Batches and Tranches the one rejection before a cold read saves
2,108, enough to cover an extra 1,296 on deployment and 134 on the other
calls. On Sharing three such rejections save 6,324. The planner can keep
the smaller default image when the profile has fewer oversized inputs.

For Rate, the same search without packing selects a 94-byte image costing
651,804 including deployment. Packing saves 44,204 on this history. Compared
with the lowest individual reference cost per transaction, each getter is
26 more expensive than a stored price. The first nonzero write costs 17,129
more than updating an already nonzero packed slot. The biased layout avoids
that initialization cost at deployment. The other five writes cost 29 more
each. Six of 13 rejected calls cost 23–79 more, while the three rejections
for oversized inputs save 2,093–2,137 each.

Run `python3 scripts/test_affine_ranges.py --gas --linked` to exercise the
ordinary and pinned layouts, swapped factors, merged checks in both orders
and independent rejection of modified bytecode.

Run `python3 scripts/test_auto_packing.py --gas --linked` to check field
boundaries and a compatible upgrade that reorders fields and adds a slot.
The test also changes a shift in the runtime and the creation suffix and
regenerates proof inputs. It requires a proof failure in Lean.
