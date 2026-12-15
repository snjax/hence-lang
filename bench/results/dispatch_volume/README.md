# Fixed dispatch by expected call volume

Keep the default for frequently used contracts. In these three histories
`--expected-calls 100` saves 12,724–14,932 gas on deployment, but the average
successful call becomes more expensive. Product's `sellY` costs 64 more gas
per trade. With only this method, the default recovers its deployment
premium on trade 216.

## Reproduce

Run from the repository root on x86-64 Linux with the project Lean toolchain.

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=2 python3 bench/dispatch_volume.py --check
```

The runner builds six temporary packages with `python3 scripts/fem.py build
examples/fixed/NAME.lean DIR --engine fixed --trust native`. The second build
for each contract adds `--expected-calls 100`. It compiles the references,
repeats each history on Cancun Anvil and checks all three data files.
Use `--write` to regenerate them. Only use trusted local Lean inputs.

At revision `5fe34993`, the default selects an indexed table for all three
contracts. The flag selects linear dispatch here. The [cost model](../../../backend/fixed_dispatch.py)
compares deployment plus the estimated routing cost of 100 valid calls
uniformly distributed across the methods. For 4–22 methods, it considers
linear dispatch and additional indexed tables with at most two comparisons
per bucket. For 1–3 methods it retains linear dispatch. The flag preserves
the transient guard and ABI checks.
The benchmark runs the original histories at their actual lengths.

## Measured receipt gas

| Contract | Build | Bytes | Deploy | Successful calls | Reverted calls | All calls | Deploy + calls |
|---|---|---:|---:|---:|---:|---:|---:|
| Product | Default | 463 | 199,129 | 775,474 | 722,690 | 1,498,164 | 1,697,293 |
| Product | 100 | 399 | 185,325 | 775,800 | 724,004 | 1,499,804 | 1,685,129 |
| Buckets | Default | 423 | 189,266 | 469,438 | 558,500 | 1,027,938 | 1,217,204 |
| Buckets | 100 | 354 | 174,334 | 470,112 | 560,145 | 1,030,257 | 1,204,591 |
| Treasury | Default | 321 | 167,798 | 362,098 | 3,664,968 | 4,027,066 | 4,194,864 |
| Treasury | 100 | 262 | 155,074 | 362,216 | 3,669,973 | 4,032,189 | 4,187,263 |

The following differences are gas per successful transaction, measured as
the 100-call build minus the default. Each method had the same difference
on every observed success.

| Contract | Differences by method in declaration order | Uniform mean |
|---|---|---:|
| Product | reserveX −24, reserveY −2, supply +20, sellX +42, sellY +64 | +20 |
| Buckets | manager −24, rotateLeft −2, appoint +20, available +42, rotateRight +64, move +86, pending +108 | +42 |
| Treasury | stored −24, fund −2, withdraw +20, pay +42 | +9 |

For these two images alone, dividing the deployment premium by the uniform
mean gives the first call count where the default is cheaper, rounded up.
These estimates are 691 for Product, 356 for Buckets and 1,414 for Treasury.
They exclude reverts. The compiler can choose a third image at other volumes.

[summary.tsv](summary.tsv) compares the same builds with one guarded image
per reference compiler, chosen by deployment plus all calls, then runtime
size and label. [calls.tsv](calls.tsv) keeps those images for every row.
For Product, the 100-call build saves 27,642 gas over the best Solar history.
For Buckets, it saves 2,269 on deployment against Solar but costs 935 more
over the history. It saves 3,981 over Lithe and 61,396 over solc for that history.

## Scope and trust

* All totals include transaction data charges and refunds, a successful
  deployment and every direct `call` row. Failed constructor attempts
  (`create_control`), synthetic peer transactions (`probe`), token preparation
  and relay transactions are excluded. Both Fixed packages must have the
  same source, ABI and peer assumptions and pass the same assertions.
* [Product](../product/README.md) has 13 successes and 27 reverts with two
  real ERC-20s. Separate probes exercise callback blocking, return data
  checks and rollback. [Buckets](../fixed_profile/README.md) has 15 successes
  and 25 reverts. [Treasury](../treasury/README.md) has seven successes and
  168 reverts because the test exercises every truncated input length.
  This deliberately skewed test has no reference compiler comparison.
* Product and Buckets use guarded reference builds. Product uses the lock
  across token calls. Buckets has no external calls. Fixed checks the lock
  on entry and writes zero to the transient slot on updates to enforce the
  static-call restriction. Guarded Buckets references set and clear a lock
  in source, though optimizers may remove writes.
* The run covers solc legacy and viaIR, Solar gas and size at 1, 200, 10,000
  and 1,000,000 runs, and Lithe once (Prague target).
  Product includes both lazy and eager Solidity reads, for 33 configurations
  versus 17 for Buckets. Byte-identical images share one execution.
  Reference constructors accept an extra byte that Fixed rejects. Static
  failures on rejected updates may differ after compiler optimization.
  These are differential tests with sufficient gas.
* [measurements.json](measurements.json) includes the tool versions, hashes
  and the complete typed trust report for each `FormalEVM.Request.delivered`
  theorem. Each native build trusts six additional `native_decide` facts for
  Product and Treasury or seven for Buckets. Buckets proves local
  `Timed.Total`. Product and Treasury have `abi-only` certificates with
  `Timed.TotalWithPeers`, require `Coverage.SupportedSeries` and accept only
  a true acknowledgement. The file records their external assumptions.
  Running the test tokens gives no formal composition guarantee.
