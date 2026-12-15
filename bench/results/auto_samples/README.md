# Binary division and bounded arguments in the public auto compiler

The three programs under [bench/auto_samples](../../auto_samples) use the
same source language and command as user projects. No method-specific Lean
proof or layout hint is supplied. From the repository root on x86-64 Linux,
with the project's Lean toolchain installed, run

```sh
python3 bench/toolchain.py
python3 scripts/test_auto_binary.py
python3 bench/auto_samples.py --check
```

The first command installs digest-pinned tools under `.work/bench`. The
second verifies mixed unsigned bounds and a strict capacity constraint.
It also changes a quotient shift from 72 to 71 in both the runtime and the
deployed image and requires rejection in Lean. The benchmark runs
`scripts/fem.py build SOURCE DIRECTORY --engine auto` for each contract
with default trust. Use `--packages DIR` to run the independent
`fem.py verify` on previously built `DIR/<contract>` packages instead.
Use `--write` in place of `--check` to refresh all three result files.

## Effect of the compiler change

The baseline is commit `89c6e41`. Its benchmark uses the same inputs and
reference compilers. To replay it in isolation, run
`git worktree add --detach ../formal-evm-baseline 89c6e41` and run the first
and third commands there. The baseline retains the full JSON and summary.

| Contract | Runtime bytes | Deployment gas | Successful calls, sum | Reverted calls, sum |
|---|---:|---:|---:|---:|
| FractionalMeter | 110 → 89 | 76,839 → 72,489 | 166,484 → 166,412 | 198,803 → 198,758 |
| ParcelIndex | 116 → 95 | 78,077 → 73,785 | 257,116 → 257,100 | 170,990 → 170,990 |
| SpotValue | 83 → 52 | 70,855 → 64,489 | 108,053 → 107,998 | 150,998 → 150,980 |

A quotient by a binary constant can use a short shift even when no
remainder is requested. The scheduler also tries two upper-bound checks
as shifts followed by OR. Candidate selection compares both code length and
execution costs. Invariant matching folds constant expressions before
looking for redundant checks. Against the baseline 25 calls cost less and
22 cost the same. All reference images and gas measurements were unchanged.

## How to read the comparison

* [summary.tsv](summary.tsv) picks the single image per family minimizing
  one successful deployment plus all calls in order. Each transaction uses
  receipt gas including intrinsic gas. Deployment with 1 wei, static probes
  and cross-checks of committed views are excluded from these totals.
* [calls.tsv](calls.tsv) gives each reference family its own minimum per
  transaction, potentially combining different settings. Positive
  `auto_minus_best` means auto costs more. Auto beat the best of the 17
  on 19 of 23 successful calls and 8 of 24 rejected calls. The four
  successful exceptions were `ParcelIndex.batch`, where Solar used 25
  less gas per call. Among single reference images, the cheapest sums
  for successful calls alone were 166,478, 257,144 and 108,103 gas in the
  contract order above. Solar also beat auto on deployment by 2,530 gas
  for FractionalMeter and 3,394 for ParcelIndex. SpotValue deployed
  for 1,360 less than the best reference.
* [measurements.json](measurements.json) includes source and bytecode hashes,
  every compiler label, input, expected output and post-state, individual gas
  and the separately measured constructor rejection. Identical images share
  a replay after checking each ABI, mutability and selector map.

All 17 references use the pinned [toolchain](../../toolchain.py). Solc
0.9.0 uses legacy and via-IR, Solar 0.3.1 uses gas and size, each for
1, 200, 10,000 and 1,000,000 runs. Lithe 0.7.0 targets Prague. Every image
executes under Cancun on Anvil 1.4.4. Solidity and Lithe use explicit shifts
and the same bounded, unchecked operations where the input guards or
reachable storage imply word safety. ParcelIndex also exercises ordinary
division by 100.

The harness deploys real initcode, checks the returned runtime, alternates
two callers and compares raw receipts and traces with an independent
integer model. Checks include trailing data, short and unknown calls,
empty calldata, nonzero value, range boundaries, balance, the declared
storage slot, view results and absence of events or nested calls. An
ephemeral caller in a separate trace simulates STATICCALL for each zero-value
case. It does not change the benchmark deployment. These finite histories
compare the reference implementations on the selected workload. Only the
auto images are certified against their DSL sources.
