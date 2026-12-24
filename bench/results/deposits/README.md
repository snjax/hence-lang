# Fixed Deposits on Cancun

From the repository root on x86-64 Linux with the project Lean toolchain, run

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=1 python3 bench/deposits.py --check
```

The check rebuilds [Deposits](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Deposits.lean) through
`scripts/hence_alpha.py build --engine fixed --trust native`, compiles both references
and repeats the transactions on a private Anvil. Add `--package .work/Deposits`
to verify an existing native build. Use `--write` to replace the measurements.

## Gas

| Transaction | Fixed | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| Deploy | 103,455 | 119,650 | 109,046 | 117,167 |
| First nonzero deposit | 83,016 | 83,107 | 83,067 | 83,136 |
| Deposit same amount again | 48,816 | 48,907 | 48,867 | 48,936 |
| Read cumulative amount | 23,345 | 23,448 | 23,365 | 23,367 |
| Insufficient allowance | 28,792 | 28,880 | 28,836 | 28,810 |
| Deposit with ETH | 21,408 | 21,247 | 21,224 | 21,235 |
| Overflow after peer success, separate control | 41,458 | 41,824 | 41,667 | 41,723 |

[calls.tsv](calls.tsv) gives each compiler's minimum for each transaction.
[summary.tsv](summary.tsv) chooses **one** configuration per compiler for
deployment and 17 transactions with a real ERC-20. The history includes six
successful deposits, two reads, three token failures and six rejected inputs.
Gas includes transaction calldata and refunds. The total excludes token
deployment, funding, approvals, invalid deployments and the separate controls.

The 126-byte runtime uses `MSIZE` for new argument words and retains a
deposit operand across the call. Compared with the 131-byte build at
`3545584c`, deployment saves 1,086 gas and each successful deposit saves
6. Reads and reverts in the main history cost the same. The separate
post-call overflow control also saves 6.

Fixed spends 654,283 gas over this history, saving 5,323 against Solar,
13,788 against Lithe and 16,801 against solc. Against Solar, deployment saves
5,591 gas and successful transactions save 346. **Calls alone cost 268 more**
than Solar over this history (550,828 vs 550,560). The three token failures
cost less on Fixed, but malformed inputs and calls with ETH cost 100 to
184 more than the best reference. Fixed spends 100 gas reading the transient
lock before input validation on every rejected input. The last column of
`calls.tsv` counts only the client's transient storage operations.

## Semantics and limits

* Each run starts from the same snapshot with a real
  [ERC-20](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/token.creation.hex) deployed via its constructor.
  The benchmark deploys the clients with the same token address, checks the ABI
  and selectors and compares exact call data, return bytes, event order, balances,
  finite and unlimited allowances, client storage and ETH balance. Every short
  prefix of a deposit fails. Extra runtime calldata succeeds. Constructors
  reject value, dirty address bits and truncated arguments. **One extra
  constructor byte is rejected by Fixed and accepted by all references**.
  This difference is recorded separately and excluded from the gas comparison.
* Both [Solidity](../../fixed_profile/Deposits.sol) and
  [Lithe](../../fixed_profile/Deposits.lithe) acquire a transient lock before
  calling `transferFrom`. They require a successful 32-byte reply equal to
  one. After that reply they check unsigned addition for overflow and revert
  with empty data on failure. An ordinary Solidity checked addition would
  return a panic code. The client also returns an empty revert when the
  ERC-20 supplies a typed error. The harness checks both levels of the trace.
* The real token supply cannot push this client's balance past the word
  limit. A separate test peer acknowledges a deposit that reaches the maximum.
  A subsequent deposit of one must revert **after** a successful call to the
  peer and roll back the peer's write and log. A deposit of zero then succeeds.
  The peer also attempts nested reads and writes during each deposit. Both
  must fail. It tests noncanonical booleans, 0, 31, 32, 33 and 64 byte replies
  and child reverts. These controls are priced separately. Lithe materializes
  complete replies. Extremely large replies and gas exhaustion are outside
  this comparison.
* An untimed relay makes two deposits in a transaction to test lock release
  and atomic rollback on failure of the second. An untimed static-entry
  probe uses a temporary caller override in `debug_traceCall` and checks that
  the first lock write fails before calling the peer.
* [measurements.json](measurements.json) records compiler versions, hashes,
  assumptions and all histories. Identical creation and runtime pairs share
  one measurement across eight solc, eight Solar and one Lithe configuration.
  Lithe targets Prague. All transactions execute on Cancun. The Fixed build
  uses six additional `native_decide` facts. Its `abi-only` profile requires
  `Coverage.SupportedSeries` and states totality through `Timed.TotalWithPeers`.
  The comparisons cover these concrete inputs. They do not establish universal
  equivalence or a composition proof with this token.
