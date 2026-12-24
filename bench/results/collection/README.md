# Fixed Collection on Cancun

From the repository root on x86-64 Linux with the project Lean toolchain, run

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=1 python3 bench/collection.py --check
```

The check rebuilds [Collection](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Collection.lean) from
trusted sources with `scripts/hence_alpha.py build --engine fixed --trust native`, compiles
both references and repeats the transactions on a private Anvil. To verify an
existing native build, add `--package .work/Collection`. Replace `--check` with
`--write` to regenerate the data.

## Results

| Transaction | Fixed | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| Deploy | 111,893 | 136,566 | 117,691 | 134,879 |
| First nonzero collection | 83,007 | 83,085 | 83,055 | 83,105 |
| Repeat same amount | 46,007 | 46,085 | 46,055 | 46,105 |
| Read stored amount | 23,345 | 23,462 | 23,387 | 23,367 |
| Read token balance | 28,293 | 28,362 | 28,280 | 28,455 |
| Insufficient allowance | 28,814 | 28,892 | 28,858 | 28,810 |
| Collect with ETH | 21,430 | 21,247 | 21,224 | 21,235 |

[calls.tsv](calls.tsv) reports each compiler's minimum for each transaction.
[summary.tsv](summary.tsv) chooses **one** configuration per compiler to
minimize deployment plus 21 transactions against the same ERC-20. These include
six successful collections, four successful reads and eleven reverts. A positive
difference means Fixed uses more gas. Receipt gas includes calldata and refunds.
Setup, token deployment, approvals, rejected deployments and separate test doubles
are excluded from the total.

Fixed uses 757,131 gas over this history, 5,261 less than the best Solar
configuration. Deployment saves 5,798 gas. Successful calls save another 372,
while reverts cost 909 more. Excluding deployment, Fixed spends 537 more gas
than Solar across the 21 transactions.

The 165-byte runtime checks the token's status, return length and returned
boolean together. Compared with the 171-byte build at `3545584c`, the new
argument stores and retained stack operand save 1,296 gas on deployment,
6 on each successful `collect` and 1 on each successful `balance`. The 11
reverts in this history cost the same as before. The net saving is 1,334 gas.

For individual transactions, `balance()` costs 13 more than the best Solar
result. It comes second in the linear selector table, where each extra
comparison costs 22 gas. An insufficient allowance or balance costs 4 more
than Lithe. The Fixed dispatcher also reads the transient lock before rejecting
malformed inputs. This costs 100 gas even on an empty call. The last column of
`calls.tsv` counts the outer contract's transient operations only.

## Scope and comparability

* [Solidity](../../fixed_profile/Collection.sol) uses assembly for the two exact
  token requests and their return checks. [Lithe](../../fixed_profile/Collection.lithe)
  uses `Evm.staticCall` and deferred `Evm.call` with raw byte responses. Both
  references have the same address constructor, function selectors, input and
  output types and mutability as Fixed. [measurements.json](measurements.json)
  records input data, assumptions, tool versions, hashes and gas for all eight
  solc, eight Solar and one Lithe configurations. Byte-identical pairs of init
  and runtime code share one measurement. Lithe targets Prague. All measured
  transactions run on Cancun.
* Each configuration starts from the same snapshot with a real
  [ERC-20](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/token.creation.hex) deployed by its own creation
  code. Collection is created with the same token address. The runner checks
  exact calldata, empty outer reverts, typed ERC-20 errors, ERC-20 logs, balances,
  allowances including unlimited approval, client storage and ETH balance.
  Extra runtime calldata succeeds. Every truncated prefix of a valid collection,
  unknown selectors and calls with value fail. Constructors reject short and
  dirty addresses and value. One extra constructor byte is rejected by Fixed
  and accepted by every reference. That case is recorded separately and untimed.
* Each valid entry reads the transient lock. A collection acquires it before
  calling `transferFrom`, writes the amount after a successful reply and clears
  the lock. An untimed static-entry probe uses a temporary caller override in
  `debug_traceCall` to check that this method fails before any child call. An
  untimed relay calls twice within one transaction to check release on success
  and atomic rollback on a failed second transfer.
* A separate peer tries two nested reads and a write during collection. All
  three must fail. A nested read during `balance()` must return committed state.
  The peer also replies with 0, 31, 32, 33 or 64 bytes or reverts. Reads require
  one successful word. Transfers require that word to equal one. A rejected
  transfer response rolls back the peer's log and storage as well. Lithe
  materializes the complete reply, so extremely large replies and gas exhaustion
  fall outside this comparison.

The Fixed build uses seven additional `native_decide` facts. Its `abi-only`
external profile requires `Coverage.SupportedSeries` and states totality through
`Timed.TotalWithPeers`. The runner checks concrete histories. It establishes
neither a proof of composition with this particular token nor universal
equivalence of the references.
