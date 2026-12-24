# Comparison of Flash lender in Cancun

[Table](results/flash.tsv) shows the full gas cost on Anvil receipts. Lines contain minimums for each compiler. For the final lines, the costs of one assembly are first added up, then the best assembly is selected. Negative `candidate_minus_best` means saving relative to a better competitor. [JSON](results/flash-configs.json) contains the costs of each configuration and checksums. Coinciding bytes are measured once.

On the verified images, the lender occupies 455 bytes and costs 151683 gas when creating. The best third-party build is 458 bytes and 152331 gas. On six successful requests to a full-time borrower, the savings are 369 gas. On four early failures, the lender spends an additional 8 to 39 gas relative to the best result in its line. This is a dormant `repay` call, zero amount, lack of funds from the lender and zero address of the borrower.

The price of compactness is seen when compared to the commit `347ff79` image. After combining the two balance reads, the lender’s size shrank from 480 to 455 bytes, and the cost of creating it shrank from 157073 to 151683 gas. In each of the six successful loans with a full-time borrower, the full cost of the call increased by 56 gas. If you use only such loans, the previous option becomes cheaper with the 97th call. This option is not included in the columns of third-party compilers.

## How to repeat

You'll need Lean from `lean-toolchain` and [local tools](README.md#conditionalities) from `.work/bench`. Commands run at the root checkout.

```sh
python3 bench/flash_compare.py
python3 bench/flash_compare.py --offline
```

The first command reassembles [AnvilHistory](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Flash/AnvilHistory.lean), reads bytes and calls from Lean, compiles [Solidity](Flash.sol) and [Lithe](Flash.lithe), measures them at the local node, and reconciles both files. The flag `--write` will replace the table and JSON after running. The second command compares the source hashes, versions in the image, sizes and bytes of the candidate, all six inputs and budgets of the reference history, configuration coverage and a numerical table based on saved results. Re-execution and verification of Lean are not included.

Measurements are made in Anvil 1.4.4 with Cancun, without an access list. Comparisons are solc 0.9.0 (legacy, viaIR, without CBOR), Solar 0.3.1 (gas, size) at runs 1, 200, 10000 and 1000000 for Cancun, and Lithe 0.7.0 for Prague. All measured paths Lithe are executed in the same Cancun. The [tool versions and hashes](toolchain.py) is checked before launch.

## What exactly is being compared

Only the lender changes. For it, methods, addresses, state variables, callback verification, event, `Underpaid` error, and access phases are fixed. In Solidity, sending packages and checking responses is recorded on Yul so that all implementations match the call format and empty data when the error occurs. Lithe uses its own typed interfaces. The addition of the fee to the original balance is based on the limitation of the emission of the verified token to 10²⁴. Overflow of the accumulated fee is checked explicitly.

Each option starts in the same state. The lender and ERC–20 are created by the real transactions, then the code and the initial slot release are transferred to the 256 and 30 addresses specified in the profile. The cost of creating a lender, including the placement of the code, is taken into account. Call transactions include base cost, calldata, all enclosed calls and gas returns. Preparation of the stand, creation of dependencies and transfers for replenishment of the balance are not included in the table.

- `demo` uses two transfers and four loan attempts from [Anvil.script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Flash/AnvilHistory.lean). Calldata, sender, owner, code address, ETH value, mode and budget of each frame are checked. The node creates a borrower with nonce 2 at the calculated address. The constructor gives the 31 permission. 31 and 1 loans roll back, 10 and 19 pass. The balances are 102 for the lender and 3 for the client. Permission's exhausted.
- `read` measures `feesPaid()` at zero and after two fees. Outside of the credit, decoding, extra tail, incorrect address, ETH ban, static rest calls, and embedded read, reissue, and static payment attempts during `onFlash` are separately checked. The overflow check sets the counter in `2^256 - 1` in a separate picture. All four child calls are successful, and an external loan reverts their results.
- `fee` runs a different history with the same borrower runtime at 20. The booth sets the permission for the exact amount of four loans and fees. The sums of 999, 1000, 1001 and 2000 check the transitions of the entire `1 + n / 1000` fee.
- `denied` and `extra` also check the behavior of [test borrower](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/flash.py). He pays less than what is required, refuses the deal, returns the word 2 instead of true, or pays with excess. Accurate error data and actual balance increase are checked. The overpayment increases the balance by 3, the counter of fees by 1.

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/flash_compare.py) compares status and outcome, events, balances, allowance, slot fees, and nested tracks, including subframes of cancelled transactions. When comparing the enclosed calls, two fields of gas use and budget are excluded. The image contains the hash of the coiled track. Equality of measured histories does not guarantee the equivalence of all compilers for arbitrary inputs. The terms of proof for the candidate’s bytecode, including restrictions on the borrower’s third-party code, are listed by [profile documentation](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Flash/README.md).
