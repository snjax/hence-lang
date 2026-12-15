# Fixed Deposits on Cancun

From the repository root on x86-64 Linux with the project Lean toolchain, run

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=1 python3 bench/deposits.py --check
```

The check rebuilds [Deposits](../../../examples/fixed/Deposits.lean) through
`scripts/fem.py build --engine fixed --trust native`, compiles both references
and repeats the transactions on a private Anvil. Add `--package .work/Deposits`
to verify an existing native build. Use `--write` to replace the measurements.

## Gas

| Transaction | Fixed | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| Deploy | 104,541 | 119,650 | 109,046 | 117,167 |
| First nonzero deposit | 83,022 | 83,107 | 83,067 | 83,136 |
| Deposit same amount again | 48,822 | 48,907 | 48,867 | 48,936 |
| Read cumulative amount | 23,345 | 23,448 | 23,365 | 23,367 |
| Insufficient allowance | 28,792 | 28,880 | 28,836 | 28,810 |
| Deposit with ETH | 21,408 | 21,247 | 21,224 | 21,235 |
| Overflow after peer success, separate control | 41,464 | 41,824 | 41,667 | 41,723 |

[calls.tsv](calls.tsv) gives each compiler's minimum for each transaction.
[summary.tsv](summary.tsv) chooses **one** configuration per compiler for
deployment and 17 transactions with a real ERC-20. The history includes six
successful deposits, two reads, three token failures and six rejected inputs.
Gas includes transaction calldata and refunds. The total excludes token
deployment, funding, approvals, invalid deployments and the separate controls.

The 131-byte runtime at `5fe34993` stores the checked sum directly from the
stack. Relative to `c45ca3a5` this saves one byte, 216 gas on deployment and
3 gas per successful deposit. Reads and reverted calls are unchanged.

Fixed spends 655,405 gas over this history, saving 4,201 against Solar,
12,666 against Lithe and 15,679 against solc. Against Solar, deployment saves
4,505 gas and successful transactions save 310. **Calls alone cost 304 more**
than Solar over this history (550,864 vs 550,560). The three token failures
cost less on Fixed, but malformed inputs and calls with ETH cost 100 to
184 more than the best reference. Fixed spends 100 gas reading the transient
lock before input validation on every rejected input. The last column of
`calls.tsv` counts only the client's transient storage operations.

## Semantics and limits

* Each run starts from the same snapshot with a real
  [ERC-20](../../../backend/token.creation.hex) deployed via its constructor.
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
