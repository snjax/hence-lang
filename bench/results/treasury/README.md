# Fixed Treasury on Cancun

These measurements use the compiler at `29638c25`. Run the commands below
from the repository root at that revision on x86-64 Linux with the project
Lean toolchain. For Treasury after the shared unlock optimization, see the
[current compiler comparison](../treasury_compare/README.md).

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=1 python3 bench/treasury.py --check
```

The runner builds [Treasury](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Treasury.lean) with
`scripts/hence_alpha.py build --engine fixed --trust native`. Add
`--package .work/Treasury` to verify an existing native package. Use
`--write` to regenerate the tables. Only build trusted local Lean sources.

## Receipt gas

| Block | Transaction | Outcome | Gas |
|---:|---|---|---:|
| 6 | Deploy with token address | Success | 165,836 |
| 9 | Fund 60 with a trailing word | Success | 83,359 |
| 10 | Fund 21 with 20 allowance left | Revert | 28,801 |
| 171 | Payer tries to pay 1 | Revert | 24,029 |
| 178 | Manager withdraws 12 with a trailing word | Success | 58,193 |
| 179 | Pay 13 with 34 trailing bytes | Success | 58,610 |
| 180 | Pay 3 to the largest address | Success | 58,222 |
| 181 | Pay 1 to the zero address | Revert | 28,795 |
| 184 | Fund 20 | Success | 44,003 |
| 185 | Pay remaining 52 | Success | 36,322 |
| 186 | Read the last amount funded | Success | 23,369 |

The 312-byte runtime saves nine bytes and 1,962 deployment gas relative
to the build at `3545584c`. The two successful `fund` calls save 6 gas each.
The four successful payouts and three rejected payouts save 2 each. Other
direct calls keep the same cost. The history deliberately exercises every
truncated calldata length. Its mix of operations is a regression test for
the Fixed compiler only.

## Scope

* [calls.tsv](calls.tsv) lists the five constructor attempts and all
  direct Treasury transactions in block order. Gas includes calldata,
  child execution and refunds. Caller indices refer to Anvil accounts
  starting at zero. The manager is account 2 and the payer is account 1.
* The [integration test](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_fixed_treasury.py) deploys
  a real [ERC-20](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/token.creation.hex) and checks exact
  token requests, balances, allowances, logs, Treasury state and rollback.
  The test also verifies that a call through a relay lacks the manager's
  authority. Token setup and transactions sent to the relay are excluded.
  The runner adds one final mined `stored()` read returning 20.
* [measurements.json](measurements.json) records the source and image
  hashes, Anvil version and certificate assumptions. The native build
  uses six additional `native_decide` facts. Its `abi-only` certificate
  assumes `Coverage.SupportedSeries` and states totality through
  `Timed.TotalWithPeers`. This measurement exercises a specific token
  without claiming a formal proof of composition.
