# Product dispatch by call frequency

## Results

**Deployment** falls from 197,401 to 183,597 gas with any of the three
forecasts. The runtime shrinks from 455 to 391 bytes. **Calls alone** are
cheapest with the default on the full mixed workload. Including deployment,
the reads forecast saves 10,782 gas over the default and 49,698 over the
cheapest competing build.

Relative to `3545584c`, appending new words with `MSIZE` saves 1,728 gas
on deployment and 336 across 240 calls in each layout. The 94 successful
trades save 3 each, seven successful supplies save 6 each and four token
refusals during trades save 3 each.

Receipt gas from [best.tsv](best.tsv), with one deployable reference build
per cell. All four Fixed builds run both 100-call periods.

| Transaction group | fixed | uniform | swaps | reads | solc | Solar | Lithe |
|---|---:|---:|---:|---:|---:|---:|---:|
| Deploy | 197,401 | 183,597 | 183,597 | 183,597 | 249,410 | 206,050 | 264,097 |
| Initial 13 successes | 775,438 | 775,764 | 775,676 | 775,764 | 778,526 | 776,845 | 779,391 |
| Initial 27 reverts | 722,678 | 723,992 | 723,134 | 723,794 | 725,640 | 723,060 | 735,394 |
| 100 calls, mostly swaps | 6,020,872 | 6,024,918 | 6,020,518 | 6,023,246 | 6,048,093 | 6,031,321 | 6,056,734 |
| 100 calls, mostly reads | 2,789,836 | 2,789,130 | 2,792,650 | 2,789,042 | 2,802,049 | 2,793,212 | 2,798,806 |
| All 240 calls | 10,308,824 | 10,313,804 | 10,311,978 | 10,311,846 | 10,354,520 | 10,332,821 | 10,370,325 |
| Deploy and 240 calls | 10,506,225 | 10,497,401 | 10,495,575 | 10,495,443 | 10,641,228 | 10,545,141 | 10,634,422 |

Matching the forecast saves 354 gas in the swaps period and 794 in the
reads period compared with the default. Using the opposite forecast costs
2,374 and 2,814 extra gas respectively. These deltas against the default
measure the effect of changing both the routing layout and method order.
Against the uniform linear layout, matching the forecast saves 4,400
and 88 gas respectively.

### Where Fixed loses

* The cheapest Fixed read of `reserveX` costs 23,345 gas, one more than
  Solar. The default trails by 25. Moving the swaps first makes both
  reserve reads more expensive than Solar by 45 and one gas respectively.
  Every successful supply or trade beats the cheapest competitor on that
  transaction, across all four Fixed builds.
* The reads forecast spends 734 more gas than Solar over 27 reverts. It
  loses to the per-transaction minimum on 14 of them. Twelve malformed
  or value-bearing calls cost 114–250 more gas, a zero denominator costs 22
  more and the first token refusing supply costs seven more. The
  default wins the revert subtotal by 382 gas. The Fixed entry guard
  checks the lock even on malformed input.

## Reproduce

From this checkout on x86-64 Linux with
the project Lean toolchain installed, run

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=2 python3 bench/product_weights.py --check
```

Use `--write` to regenerate this directory. The test builds four temporary
[Product](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Product.lean) packages with
`scripts/hence_alpha.py build examples/fixed/Product.lean DIR --engine fixed --trust native`.
Only use trusted Lean sources. The forecast is fixed before deploying any
contract. Each weight translates to one `--call-weight METHOD=N` option.

| Build | `--expected-calls` | sellX | sellY | reserveX | reserveY | supply |
|---|---:|---:|---:|---:|---:|---:|
| fixed | omitted | | | | | |
| uniform | 100 | | | | | |
| swaps | 100 | 40 | 40 | 9 | 9 | 2 |
| reads | 100 | 4 | 4 | 45 | 45 | 2 |

## What the forecast changes

The default uses a jump table. All three forecasts choose linear dispatch.
At 100 calls the cost model retains the shared strict `CALL` helper in all
three layouts. Methods with the same weight keep their declaration order.
The table below measures routing only. It excludes the shared lock and
per-method checks. Each successive comparison costs 22 gas.

| Build | sellX | sellY | reserveX | reserveY | supply |
|---|---:|---:|---:|---:|---:|
| fixed | 57 | 57 | 57 | 57 | 57 |
| uniform | 99 | 121 | 33 | 55 | 77 |
| swaps | 33 | 55 | 77 | 99 | 121 |
| reads | 77 | 99 | 33 | 55 | 121 |

## What runs

The [driver](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/product_weights.py) uses the [Product fixture](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/product.py).
Each distinct creation and runtime pair starts from the same Cancun Anvil
snapshot with two deployed ERC-20s. Every build runs all of the following
transactions in order, including the period outside its forecast.

1. The [original 40 calls](../product/README.md) exercise 13 successes and
   27 reverts. This leaves funded reserves and two unlimited allowances.
2. The swaps period has 40 pairs of trades and nine pairs of reserve reads.
3. The reads period has four pairs of trades and 45 pairs of reserve reads.

Each 100-call period also supplies 10 X and 20 Y twice. Each trade pair
sells 10 X and then 20 Y with a minimum of one output unit per trade.
The periods are synthetic. All 240 calls, including reads, use mined
transactions. The checks compare return and revert data, both token calls,
event order, reserves, balances, allowances and lock operations. The
[dispatch cost model](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/fixed_dispatch.py) predicts the
difference from default for each successful call. The test checks that
prediction independently against receipt gas.

Gas includes intrinsic charges and refunds. The complete total counts
one successful Product deployment and all 240 calls. Funding, approvals,
token creation, four failed constructor controls and 20 synthetic
callback controls stay outside the total. Those extra controls still run
on every image.

## Data and limits

* [summary.tsv](summary.tsv) reports each build separately. [best.tsv](best.tsv)
  selects one reference build per compiler per metric. Its totals cannot
  combine different builds. [calls.tsv](calls.tsv) instead shows the
  cheapest image for each individual transaction per compiler.
* The [same guarded references](../product/README.md#comparability) cover
  16 solc settings, 16 Solar settings and one Lithe build targeting Prague.
  Identical bytecode pairs share one execution. Reference constructors
  accept an extra byte that Fixed rejects. Static failure points on rejected
  updates may differ. These results apply to transactions with sufficient gas.
* [measurements.json](measurements.json) binds the trial to compiler versions,
  source and image hashes, the four typed trust reports and the shared
  external assumptions. The Fixed proofs use `native_decide` and
  `Timed.TotalWithPeers` under `Coverage.SupportedSeries`. The contracts
  require a true acknowledgement. The ABI-only proofs do not certify the
  two ERC-20 implementations or establish general equivalence to the references.
