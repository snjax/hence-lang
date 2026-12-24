# DistinctMarket across compilers

Every constructor compares its two address arguments before storing them.
[DistinctMarket](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/DistinctMarket.lean) adds
`require (token ≠ other)` to the Fixed source. The
[runner](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/measured_compilers.py) inserts the same condition in the
[Solidity](../../fixed_profile/MeasuredMarket.sol) and
[Lithe](../../fixed_profile/MeasuredMarket.lithe) constructors before deriving
the same source variants as [MeasuredMarket](../measured_compilers/README.md).

## Gas on Anvil Cancun

Fixed deploys for **13,703 gas less than Solar** and saves **118 gas on
the ten calls combined**. Four successful trades save 152 gas. Six
reverted calls cost 34 more, so a different mix could reverse the call
ranking. Fixed trails all three on the rejected internal selector. It pays
89 more than Solar there and 21 more on the failed sellX minimum check.

Each row uses the build with the lowest deployment plus ten-call cost for
that compiler. The added gas compares deployment with the same setting
in the [original series](../measured_compilers/settings.tsv).

| Build | Init / runtime bytes | Deploy | Added gas | 4 successes | 6 reverts | 10 calls | Deploy + calls |
|---|---:|---:|---:|---:|---:|---:|---:|
| Fixed default, v00 | 410 / 336 | 171,933 | 220 | 240,714 | 232,387 | 473,101 | 645,034 |
| solc viaIR, 1 run, eager, v01 | 701 / 510 | 211,421 | 254 | 241,602 | 235,291 | 476,893 | 688,314 |
| Solar gas, 1 run, slots, v19 | 488 / 398 | 185,636 | 118 | 240,866 | 232,353 | 473,219 | 658,855 |
| Lithe Prague, lazy, v16 | 787 / 698 | 250,355 | 182 | 243,238 | 234,047 | 477,285 | 727,640 |

The Fixed comparison uses two MLOADs, EQ and a conditional jump. Its 12
extra nonzero bytes cost 192 gas in transaction data and the instructions
cost 28 gas on success. Both deployments fit in 15 words of initcode with
arguments. Solar adds just six bytes to v19. Across all 51 settings, the
runtime hashes and all ten call prices match the original series.

[Settings](settings.tsv) map to 22 distinct init/runtime pairs. See the
[individual receipts](gas.tsv), [successful execution phases](phases.tsv)
and [independent minima](minima.tsv). The lowest solc call total, 474,268,
comes from v21 with a 272,226 gas deployment. Each aggregate in the
minima table still uses a single build.

## What the runner checks

Each distinct bytecode pair starts on a fresh chain. The runner deploys
two copies of the same ERC-20 and then deploys the exchange with those
addresses. The [ten-call history](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_fixed_measured_market.py)
checks the maximum payouts, child calldata and replies, logs, reserves,
allowances and rollback. Token deployment, funding and approvals stay
outside the totals. Successful deployment includes the two encoded
addresses. Init sizes exclude those 64 bytes. Calls include receipt refunds.

After timing, three mined deployment attempts per image repeat a deployed
contract address, zero and the maximum 160-bit address. All three must
revert with empty data, no logs and no child calls. Three simulations check
that the constructor accepts a single zero in either position and a pair
that differs only in the highest address bit. In each case the simulation
must return the exact runtime. Address inequality alone cannot establish
that either address implements an ERC-20. The [recorded controls](inputs.json) include
the failed creation costs separately. Fixed spent 60,516 gas on each
nonzero pair and 60,036 on the two zeros. All images reject dirty addresses,
short arguments and attached value. Only Fixed rejects an extra byte after
the constructor arguments. The priced deployments use exactly 64 argument
bytes.

The suite also checks transient lock acquisition and release, call order,
token gas and 40 extra traces per image covering callback rejection,
nonstandard balance changes, overflow, malformed replies and reverted
transfers. The Fixed package uses six native obligations for
`Hence.Request.delivered` and an ABI-only peer model with
`Coverage.SupportedSeries`. Observations of other compilers apply to
these inputs and this fork.

## Reproduction

The measurements use the Fixed compiler and source at `4c5a874e`,
solc 0.9.0 and Solar 0.3.1 targeting Cancun, and Lithe 0.7.0 targeting
Prague. All images ran on Anvil 1.4.4 Cancun. Run from the repository
root with the pinned tools. The first check builds
the Fixed package. The second replays an existing package and measures
the same series. Use `--write` in place of `--check` to refresh these files.
Omitting `--distinct` selects the original MeasuredMarket directory.

```sh
export LEAN_NUM_THREADS=2
python3 bench/toolchain.py
python3 bench/measured_compilers.py --distinct --check
python3 scripts/hence_alpha.py build examples/fixed/DistinctMarket.lean .work/DistinctMarket --engine fixed --trust native
python3 bench/measured_compilers.py --distinct --package .work/DistinctMarket --check
```
