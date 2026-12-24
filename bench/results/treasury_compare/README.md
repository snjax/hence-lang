# Treasury with a real ERC-20 on Cancun

Reproduce from the repository root on Linux x86-64 with the project Lean toolchain.

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=2 python3 -B bench/treasury_compare.py --check
```

The check builds [Treasury](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Treasury.lean) twice through
`scripts/hence_alpha.py build --engine fixed --trust native`. To verify an existing
default package instead of rebuilding that variant, add `--package .work/Treasury`.
Use `--write` to regenerate this directory. The [original Fixed-only
series](../treasury) and [100-call forecast](../dispatch_volume) retain
their independent measurements from `29638c25`.

## Gas from receipts

| Setting | Runtime bytes | Deploy | 23 calls | Combined | 152 additional invalid calls |
|---|---:|---:|---:|---:|---:|
| Fixed default | 307 | 164,756 | 770,673 | 935,429 | 3,256,367 |
| Fixed weighted | 244 | 151,156 | 770,497 | 921,653 | 3,256,476 |
| solc viaIR 1 | 381 | 182,413 | 773,300 | 955,713 | 3,246,309 |
| Solar size 1 | 297 | 163,041 | 771,898 | 934,939 | 3,243,733 |
| Lithe | 369 | 178,444 | 772,497 | 950,941 | 3,243,971 |

[summary.tsv](summary.tsv) chooses one configuration per external compiler
by deployment plus 23 direct Treasury transactions. [calls.tsv](calls.tsv)
gives each compiler's minimum per transaction and the cost of the client's
transient instructions. The default Fixed image beats every reference on each
of the 23 calls. Solar's gas configuration has the lowest external call sum
at 771,860. Its size configuration wins on combined cost by 490 against
default Fixed because it costs 1,715 less to deploy.

The second Fixed build learns its method weights from these exact calls.
It uses `--expected-calls 23 --call-weight fund=3 --call-weight withdraw=8
--call-weight pay=11 --call-weight stored=1`. This is an in-sample comparison.
[measurements.json](measurements.json) records it separately under `weighted`,
alongside all 17 external settings and the default build. Identical creation
and runtime pairs share a measurement. Lithe targets Prague. All transactions
run on Cancun.

Weighted Fixed saves 13,600 gas on deployment and 176 over the 23 calls
compared with the default. Each `pay` saves 24 gas and each `withdraw` saves 2.
A successful `fund` costs 21 more, its rejection costs 20 more and `stored`
costs 42 more. Weighted Fixed trails the best individual setting in two
cases, by 11 gas on the rejected `fund` and 1 gas on `stored`.

Weighted Fixed beats Solar size by 13,286 gas on deployment plus the 23
calls. Its 152 additional invalid inputs cost 12,743 more than Solar size.
Including these inputs leaves a 543 gas advantage for weighted Fixed
(4,178,129 versus 4,178,672).

## Effect of sharing the unlock

Both builds now return from the last acknowledged payout to a common
unlock. Compared with `78ccbd52`, the default saves 5 runtime bytes and
1,080 deployment gas with identical receipt costs on all 175 calls.
Weighted Fixed places the unlock after the `fund` storage write. Payouts
jump past that write. This saves 8 bytes and 1,716 deployment gas relative
to the earlier weighted build. The extra jump destination costs one gas
on each of the two successful `fund` calls. No other call cost changes.

## Scope and controls

* [Solidity](../../fixed_profile/Treasury.sol) and
  [Lithe](../../fixed_profile/Treasury.lithe) implement the same address
  constructor, four function signatures, return types and mutability. The
  deploying account is the manager. A separate payer owns the tokens.
* The benchmark takes the [existing Treasury history](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/treasury.py)
  from the [integration test](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_fixed_treasury.py).
  Each image starts from the same snapshot with the same minted token.
  After client creation it replays every transaction with the same sender,
  recipient, value, gas limit and input. It compares the entire call tree
  including returned bytes and errors, receipt status, logs, final storage,
  balances and allowance. Gas usage and forwarded gas budgets may differ.
* The 23 scored calls include seven successes, twelve unauthorized requests
  and four token failures. The 152 invalid calls exercise every truncated
  prefix, nonpayable entry, dirty address bits and an unknown selector.
  They are reported separately so the exhaustive truncation sweep does not
  dominate the score. Token setup, relay calls and test doubles are excluded.
  Gas includes transaction costs and refunds.
* Traces check TLOAD and TSTORE ordering and lock values, including a lock
  before the manager check. A static entry into a well-formed write fails
  at TSTORE. A separate peer tries a nested read and write during each
  outgoing transfer. All variants block both and require a successful
  response of exactly 32 bytes encoding one. Failed acknowledgements discard
  the peer's log and preserve the stored amount.
* All four reject a short, dirty or payable constructor. Fixed rejects one
  extra constructor byte and the three reference compilers accept it.
  On a static `pay` with a dirty address, Fixed reaches TSTORE before
  validating the address and reports `StateChangeDuringStaticCall`.
  The references revert in the ABI decoder. Both paths refuse the input
  and return no data. These probes are outside the 23-call score.
* The verified claim is `Hence.Request.delivered` under the recorded
  native trust policy with six `native_decide` facts for each profile.
  The external interface is ABI-only with `Coverage.SupportedSeries` as
  a precondition. The checks against an actual token and the comparisons to other compilers are empirical.
