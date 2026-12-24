# Fixed Product on Cancun

From the repository root on x86-64 Linux with the project Lean toolchain, run

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=1 python3 bench/product.py --check
```

The source and bytecode generator match revision `5fe34993`. The check builds
[Product](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Product.lean) through
`scripts/hence_alpha.py build --engine fixed --trust native`, compiles the references
and replays the history on a private Anvil node. Add `--package .work/Product`
to verify an existing native package. Use `--write` to regenerate the data.

Product is a five-method, fee-free exchange with two reserve getters, supply
and two directions of trade. Supply credits both reserves without issuing
shares. In each direction, `checkedMax` selects the largest output satisfying
`output * (reserveIn + input) ≤ input * reserveOut`. For a positive
denominator this is `floor(input * reserveOut / (reserveIn + input))`.
Each intermediate must fit a word. A zero denominator, zero output or an
output below the submitted minimum reverts before either token call.

## Gas

| Transaction | Fixed | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| Deployment | 197,401 | 249,410 | 206,050 | 264,097 |
| Initial supply | 144,617 | 144,873 | 144,812 | 145,011 |
| Sell X at the exact minimum | 71,179 | 71,472 | 71,271 | 71,589 |
| Sell Y at the exact minimum | 71,168 | 71,495 | 71,315 | 71,611 |
| Read X reserve | 23,369 | 23,421 | 23,344 | 23,411 |
| Read Y reserve | 23,369 | 23,514 | 23,410 | 23,433 |
| Second token refuses supply | 68,217 | 68,476 | 68,383 | 68,454 |
| Overflow multiplying price numerator | 26,340 | 26,516 | 26,413 | 26,387 |
| Minimum output too high | 26,049 | 26,337 | 26,133 | 26,133 |
| Supply with ETH | 21,538 | 21,375 | 21,352 | 21,363 |
| Overflow after both calls (control) | 57,142 | 58,544 | 57,962 | 58,221 |

[calls.tsv](calls.tsv) minimizes gas separately for each row.
[summary.tsv](summary.tsv) picks one build per compiler by total receipt gas,
including calldata and refunds, over deployment and the same 40 transactions
with two real ERC-20s. These include three successful supplies, six successful
trades, four reads and 27 reverts. A positive delta means Fixed uses more gas.
Token creation, funding, approvals, failed deployments and synthetic controls
are excluded from the total.

Each row below uses the best single build per compiler for that workload.

| Workload | Fixed | solc | Solar | Lithe |
|---|---:|---:|---:|---:|
| Deployment and 40 calls | 1,695,517 | 1,787,754 | 1,712,771 | 1,778,882 |
| All 40 calls | 1,498,116 | 1,504,166 | 1,500,451 | 1,514,785 |
| 13 successful calls | 775,438 | 778,526 | 776,845 | 779,391 |
| 27 reverting calls | 722,678 | 725,640 | 723,060 | 735,394 |

The 455-byte Fixed runtime saves **17,254 gas** over Solar for the complete
history, including deployment. Calls alone save 2,335. The cheapest Solar
deployment uses the eager build, while the cheapest complete history uses lazy.

Compared with the 463-byte build at `3545584c`, using `MSIZE` to append
fresh argument words saves eight bytes and 1,728 gas at deployment. Each
successful supply saves 6 gas, each trade saves 3 and the four rejections
by a token during trades save 3 each. Reads and other reverts in the main
history cost the same.

Both X reserve reads still cost 25 gas more than Solar and
a zero denominator costs 2 more than Lithe. The 12 invalid calls with ETH,
short input or unknown selectors cost 35–186 more than their row minima.
Fixed checks the transient lock before dispatch, paying 100 gas even for
malformed calldata.

## Comparability

* Every implementation starts from the same snapshot after two real
  [ERC-20 deployments](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/token.creation.hex). The harness
  checks ABI, deployed bytes, exact inner calldata and replies, outer return
  data, event order, all four slots, reserves, token balances, finite and
  unlimited allowances. A rejection by the second token must undo the
  transfer, allowance change and log of the first. Swaps check the exact
  rounded price and the new reserve product. Cases include boundary minimums,
  truncated and extended calldata, transferred ETH and arithmetic overflow.
* The [Solidity reference](../../fixed_profile/Product.sol) uses explicit
  checks to preserve empty reverts, and assembly to require successful calls
  returning exactly one 32-byte word equal to one. The default `lazy` version
  reads token addresses after checking the price. An
  [alternative tail](../../fixed_profile/ProductEager.sol.part) from the
  internal `sell` function onwards passes both addresses as arguments.
  Its `eager` reads can save deployment gas but cost more on early failure.
  The run counts are 1, 200, 10,000 and 1,000,000. Each version runs with
  both solc pipelines and both Solar optimization goals at each count.
  [Lithe](../../fixed_profile/Product.lithe) uses deferred calls and checks
  the raw reply. Its compiler targets Prague. All executions use Cancun.
  Identical bytecode pairs share one run.
* Successful writes must take a transient lock, call both tokens, write both
  reserves and release the lock. The last column in `calls.tsv` counts only
  transient operations in Product. An untimed static-entry trace substitutes
  a caller wrapper and checks that valid writes fail at the first lock write
  before calling a token. Views succeed under static entry.
* Two separate test peers attempt both reserve reads and a supply during
  each call. All three callbacks must revert. The peers return noncanonical
  booleans, reply lengths of 0, 31, 32, 33 or 64 bytes, or revert on either
  leg. One control reaches the maximum reserve, then tries to add one after
  two successful transfers. This must roll back both peers' writes and logs.
* Constructors reject dirty address bits, ETH and truncated arguments.
  **One extra constructor byte is rejected by Fixed and accepted by all
  33 reference builds**. It is excluded from the gas comparison.
  Lithe copies full return data. Oversized replies and the limits of
  available gas are outside the measured cases.
* [measurements.json](measurements.json) includes source and image digests,
  compiler versions, scenarios, all gas results and verification assumptions.
  The Fixed build uses six additional `native_decide` facts. Its `abi-only`
  certificate requires `Coverage.SupportedSeries` and states totality through
  `Timed.TotalWithPeers`. Agreement on the tested histories does not establish
  universal equivalence or a composition proof with either token.
