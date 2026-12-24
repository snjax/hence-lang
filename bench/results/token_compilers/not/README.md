# Checking unlimited allowances in Token

In [Token.lean](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Token.lean), the `limits[owner, msg.sender] -= n unless max` record leaves the maximum allowance unchanged. On the word EVM, both `x + 1 == 0` and `NOT x == 0` are true for the maximum. Replacing `DUP1 PUSH1 1 ADD` with `DUP1 NOT` in `transferFrom` reduced the **two-byte** creation and execution code in each profile. On the Anvil Cancun, deployment became cheaper on the 432–434 gas, a series of 47 transactions on the 41–54 gas.

| Profile | Creation, byte | Runtime, byte | Deployment | Initial calls | Control calls |
|---|---:|---:|---:|---:|---:|
| uniform0 | 473 → 471 | 429 → 427 | 190 958 → 190 526 | 1 458 404 → 1 458 351 | 1 475 952 → 1 475 899 |
| uniform0_skip | 481 → 479 | 437 → 435 | 192 688 → 192 254 | 1 457 995 → 1 457 942 | 1 475 543 → 1 475 490 |
| uniform20 | 491 → 489 | 447 → 445 | 194 848 → 194 416 | 1 418 489 → 1 418 447 | 1 476 876 → 1 476 822 |
| uniform20_skip | 499 → 497 | 455 → 453 | 196 582 → 196 150 | 1 418 057 → 1 418 016 | 1 476 342 → 1 476 289 |

Each row compares [former](../unlimited/inputs.json) and the image to `invert_max=True` with the same prediction in 50 calls with the same method weights. The index indicates the expected percentage of zero transfers, `_skip` includes the `SSTORE` pass at maximum allowance. With the deployment, the recording pass remains more expensive on both series.

In the [feed-in](strict.tsv) 36 successes and 11 failures. In the `uniform20` profile, four zero `transferFrom`s bypass allowance checks and cost the same. In [test-series](positive.tsv), seven zero transfers were replaced by single transfers, resulting in 34 success and 13 failures. According to receipts, taking into account gas returns, one `transferFrom` with the check fell by 2-3 gases. The prices of the other methods have not changed. [Outcome](totals.tsv) includes successful calls and failures individually. The suffix `_not` indicates the new code, `_delta` shows the difference between the new and the old price.

## Reproduction

From the root repository on Linux x86-64

```sh
python3 -B bench/toolchain.py
python3 -B bench/token_not.py --check
```

This comparison predates the Hence namespace, the `UInt` annotations, late log windows and the early allowance check. The [script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/token_not.py) confirms the original source digest after reversing the two spelling changes and pins the pre-optimization layouts. It regenerates their proofs with the current verifier, runs `hence verify` without optimization hints and requires the published creation bytes, runtime bytes, method results and gas figures. The current proof additionally covers callbacks. Its source and trust report have new digests, which are checked against the regenerated artifacts instead of the archived proof text. Both layouts accept a suffix after the required constructor argument. Creation sizes exclude that argument and gas receipts include it.

Use `--write` to refresh the archived measurements and proof metadata.

For each image, Lean checks the certificate in `native` mode and the `PairScope` key sharing for 54 queries from both series. [Hashes and settings](inputs.json) fixes the limits of the check. Measurements refer to direct calls of a local token with an initial 10²⁴ release on the new network for each series. Input, outcome, response, events, balances and permissions are checked. Additional samples of `STATICCALL`, erroneous arguments and constructor are excluded from the sum. Gas is measured from receipts, formal warranties refer to the behavior of bytecode in the specified key area.
