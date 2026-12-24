# Direct and shared reads in two Fixed markets

A forecast of 200 calls selects a 342-byte image with inline checks for
strict balance reads. The default uses a 336-byte image with a shared
helper. In both markets the larger image costs **1,296 extra gas to
deploy** and saves **789 gas over ten calls**. For this one ten-call
history the default therefore costs **507 gas less overall**.

| Contract | Fixed profile | Deploy | 4 successes | 6 reverts | 10 calls | Deploy + calls |
|---|---|---:|---:|---:|---:|---:|
| MeasuredMarket | default | 171,713 | 240,714 | 232,387 | 473,101 | 644,814 |
| MeasuredMarket | `--expected-calls 200` | 173,009 | 240,314 | 231,998 | 472,312 | 645,321 |
| DistinctMarket | default | 171,933 | 240,714 | 232,387 | 473,101 | 645,034 |
| DistinctMarket | `--expected-calls 200` | 173,229 | 240,314 | 231,998 | 472,312 | 645,541 |

## Break-even

The compiler uses the same `linear8` dispatcher for both images. The
forecast weights the two methods equally. Six extra runtime bytes cost
1,200 gas in code deposit. Creation calldata costs 96 more. The runner
checks this difference against the linked creation cost model.

Each completed swap saves 100 gas. At this rate 13 calls recover the
deployment premium. The runner checks the [compiler's selection](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/fixed_update_image.py)
at forecasts of 12, 13 and 200 calls against the two verified images.
The [full-path estimate](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/fixed_sends.py) assumes that
execution reaches all three reads.

The observed mix saves 78.9 gas per call, so the projected break-even
point is 17 calls. At 200 calls in this mix the projection is a net
saving of 14,484 gas, including deployment. These projections use the
mean savings in the measured history. Each image ran ten measured calls
on a fresh chain. Executing the same requests again without restoring
reserves and allowances could take different paths.

In this history every executed read returns one valid word. Inlining
saves 37 gas per read, less 11 once because control already falls
through to the shared helper on first use. The internal selector fails
before any read and saves zero. The empty reserve fails after one read
and saves 26. Insufficient allowance fails after two and saves 63.
The other three failures and all four successes save 100 each.
[Individual receipts](gas.tsv) include the local cost, intrinsic gas,
token execution, refund and predicted saving. [Totals](summary.tsv)
include both thresholds.

## Checks and scope

The runner reuses the [MeasuredMarket](../measured_compilers/README.md)
and [DistinctMarket](../distinct_compilers/README.md) histories. It
checks both default images and their gas against the recorded Fixed v00
baselines. The other compilers are outside this two-profile run.
[Inputs](inputs.json) identify the code, trust, assumptions and history
by digest. DistinctMarket additionally rejects equal token addresses
during creation. Both markets use exactly 64 constructor argument bytes,
included in the receipt gas and excluded from init size.

Each image starts on a fresh Anvil 1.4.4 Cancun chain with the same two
token deployments. Funding, approvals and token deployments are excluded
from the reported totals. The shared runner checks child calls, logs,
state changes and rollbacks, the transient lock, and 40 additional
untimed probes per image. For each measured call, the runner prices
the market opcodes and stack operands from a pre-transaction trace,
including memory growth and cold accesses. It adds calldata and base
gas plus the mined child frame charges, subtracts the observed 4,800
refund on each of the last two successes and checks the result against
the mined receipt. It also checks each predicted saving against the
measured difference on successful and reverted paths.

Both builds use `--engine fixed --trust native`. The package checks
`Hence.Request.delivered` with six `native_decide` obligations.
Peer support is ABI-only and assumes `Coverage.SupportedSeries`. The gas
comparison applies to these inputs and fork. It makes no prediction for
malformed replies, arbitrary peers or low gas limits.

## Reproduction

From the repository root with the compiler at `fc8448fe` and this runner,
install the pinned tools and rebuild all four packages.

```sh
export LEAN_NUM_THREADS=2
python3 bench/toolchain.py
python3 bench/measured_reads.py --check
```

To verify saved packages before measuring, use
`python3 bench/measured_reads.py --packages .work --check` with directories
`MeasuredMarket-default`, `MeasuredMarket-200`, `DistinctMarket-default`
and `DistinctMarket-200` under `.work`. Use `--write` in place of `--check`
to regenerate only this series.
