# Short Fixed dispatch experiment

Use this standalone experiment to estimate the value of extending the router
checker. It runs the existing [Deposits](results/deposits/README.md) and
[Collection](results/collection/README.md) histories unchanged on Cancun
Anvil. Run from the checkout root with the benchmark toolchain installed.

```sh
LEAN_NUM_THREADS=2 python3 -B bench/short_dispatch.py
LEAN_NUM_THREADS=2 python3 -B bench/short_dispatch.py --collection
```

Both commands build temporary default and weighted controls via
`hence.py build --engine fixed --trust native`. The trust policy permits
`native_decide`. The ABI-only proof assumes supported child execution.
The weights count every matching selector in the history, even on a
failed invocation. No estimate of future traffic is implied. To recheck
prebuilt controls, put these two packages in `default/` and `weighted/`
under the directory supplied to `--packages`. The driver verifies both
packages and checks the exact creation and runtime bytes against its assembly.

## Measurements

The benchmark measures 20 Deposits candidates and 108 Collection candidates.
The following selection shows both compiler controls and the experiment
with the cheapest calls satisfying two constraints relative to default.
Deployment cannot cost more and no individual successful call can cost
more. The last column is the largest increase over default among successful
calls, in gas. A negative value means every success got cheaper.

| Contract | Variant | Order | Terminal | Lock OR | Runtime B | Deploy | Calls | Worst success delta |
|---|---|---|---|---|---:|---:|---:|---:|
| Deposits | Solar | | | | 150 | 109046 | 550560 | +45 |
| Deposits | default | 01 | 0 | entry | 131 | 104541 | 550864 | 0 |
| Deposits | weighted | 10 | 0 | entry | 131 | 104541 | 550688 | +22 |
| Deposits | EVM-only | 01 | 1 | 1 | 130 | 104313 | 550122 | −10 |
| Collection | Solar | | | | 190 | 117691 | 644701 | +43 |
| Collection | default | 012 | 0 | entry | 171 | 113189 | 645276 | 0 |
| Collection | weighted | 201 | 0 | entry | 171 | 113189 | 644924 | +22 |
| Collection | EVM-only | 021 | 1 | 7 | 170 | 112973 | 644850 | −4 |

Each call total counts all 17 or 21 transactions against the real token,
including failures. Solar uses the single image minimizing deployment plus
calls, as in the original comparisons. The harness compares the same state,
events, returned data, external and nested calls, and runs additional
controls with a programmable token. Costs of those controls are excluded.
Collection still costs 149 gas more than Solar on calls in the selected
experiment.

## Limits

* Order digits are zero-based method indices. Deposits uses `deposited`,
  `deposit`. Collection uses `stored`, `balance`, `collect`. The benchmark
  only assembles independent arms with one-byte destinations and selectors
  whose final byte is nonzero, excluding short input aliases.
* Terminal 1 folds the last selector mismatch (XOR) into that method's
  nonpayable and length checks. This changes the routing proof obligation.
* Lock OR `entry` keeps the transient guard before dispatch. An integer
  moves it into each arm. Bit i merges the lock and ABI checks for arm i.
  A clear bit checks the lock separately after ABI validation. An unknown
  selector can now revert before TLOAD. Every arm still checks the lock
  before running its body.
* **EVM-only** rows carry no certificate. The current checker relies on a
  specific entry guard, selector comparisons, locked path and gas schedule.
  Changing the router can change forwarded gas, out-of-gas boundaries and
  how an arbitrary peer behaves. The experiment establishes observations
  on these fixtures only. It does not change release bytecode or snapshots.
