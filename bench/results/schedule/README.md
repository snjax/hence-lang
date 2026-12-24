# Timestamp-dependent Schedule measurements

Run from the repository root with the Lean toolchain and the pinned Linux x86-64 tools.

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=2 python3 bench/schedule.py --check
```

The runner builds [Schedule](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Schedule.lean) through
`scripts/hence_alpha.py build --engine fixed --trust native`. Pass `--package DIR` to
verify an existing package against the example instead. The recorded build
used no additional trusted facts. Use `--write` to refresh the data.

Each unique bytecode pair starts at the same Cancun Anvil snapshot. The
runner sets the next block time and checks the actual mined timestamp,
receipt, returned or reverted bytes, logs, ETH balance and five storage
slots against a Python model. The history tests rising and falling prices,
retargeting, freeze, the exact deadline, access control and invalid inputs.
An independent control starts with the maximum uint256 rate. It checks that
multiplication overflow rejects reads and updates, then reads the target
at the deadline. The control and rejected deployment with value are outside
the main history total.

* [summary.tsv](summary.tsv) selects one setting per compiler and policy for
  deployment plus the 18 transactions. [calls.tsv](calls.tsv) gives independent
  minima per transaction. Positive differences mean Fixed used more gas.
* [measurements.json](measurements.json) includes inputs, hashes, compiler
  settings, gas, transient access costs and SLOAD counts for each image.
  The [Solidity](../../fixed_profile/Schedule.sol) and
  [Lithe](../../fixed_profile/Schedule.lithe) sources are local-only.
  The guarded variants add the same transient lock policy as Fixed via
  [with_lock](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/fixed_profile.py). A compiler may eliminate redundant
  stores because none of these methods makes external calls.
* Both reference languages check the rate before evaluating the price, as
  the Fixed compiler does. Failures return empty data. The interpolation
  uses monotone block timestamps and checks the intermediate multiplication
  before division. The references were tested on these histories only.
  Lithe targets Prague and all observed paths run on the same Cancun node.

## Result on the recorded images

Of the 35 settings including Fixed, 13 produced distinct creation/runtime pairs.
For the guarded comparison Fixed used 794,475 gas across deployment and the
18 calls, Solar 788,295, Lithe 793,812 and solc 828,108. Without a guard the
lowest total was 781,169 for Solar.

Fixed tests independent input bounds before reading the owner. This avoids
a cold SLOAD on three invalid requests, saving 2,120 gas each. A caller with
valid arguments and no permission pays 105 more. The net saving is 6,255.
The references in this table read the owner first. See the
[matched comparison](../schedule-inputs-first/README.md) for the same
order of checks across all compilers.

On an active ramp the rising and falling reads consumed 29,861 and 29,857
gas in Fixed, 59 and 77 below the best guarded alternatives. The initial,
frozen and deadline reads each cost 29,720 gas in Fixed and 25,530 in guarded
Solar. The opcode traces show four SLOADs in Fixed versus two in Solar on
these calls. The current shared function loads all four inputs before testing
the deadline. The references read only the deadline and target when expired.
For successful state changes both guarded Solar and Fixed spend 200 gas on
transient accesses. The Fixed compiler checks the lock and probes writability
once. These methods make no external calls. The
[forecast](../schedule-forecast/README.md) measures the same history with
code selection tuned for frequent reads of `current`. On that build the
compiler combines the rate bounds and checks the deadline first. With
[the same check order](../schedule-inputs-first/README.md), deployment saves
4,725 gas and the 18 calls cost 262 more than guarded Solar.
