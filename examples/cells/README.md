# Single-field contract

[Sample.hence](Sample.hence) stores a whole average of the current value and the new argument. `update(2)`, `update(7)`, `read()` calls will return 1, 4, 4. The reference value is zero. For the two maximum `uint256`s, the average is still imaginable, although the sum of the two requires an 257-bit. Bytecode uses the `(x & y) + ((x ^ y) >> 1)` identity. Lean proves it for all inputs.

[CheckedSum.hence](CheckedSum.hence) stores the amount. `require n <= 2^256 - 1` sets the failure before writing. The error leaves the state unchanged. [Sum and Mixed](../deferred/README.md) shows automatic protection without an explicit condition and gives a calculation of the gas for this case.

## Assembly and inspection

From the root of the repository perform

```sh
python3 scripts/cell.py examples/cells/Sample.hence --controls
python3 scripts/cell.py examples/cells/CheckedSum.hence --controls
python3 scripts/verify_cell.py examples/cells/Sample.hence .work/Sample
```

In `.work/Sample` and `.work/CheckedSum` will appear `creation.hex`, `runtime.hex`, a separate arithmetic fragment `inline.hex`, `meter.json`, `abi.json` and proof `Certificate.lean`. The directory can be set via `--output`. The `--check` flag re-builds the package and compares files without overwriting. The `--controls` flag checks for failure when changes are made to the original formula, ABI, three code fragments and each gas report field.

The `verify_cell.py` command receives the declaration from an independent source and checks the finished package without running the compiler. In a clean working tree, perform `lake build` first. Verification builds the theorem for this declaration, exact bytes from the package and numbers from `meter.json`, checks ABI from the source text, and re-checks three new modules through `leanchecker`. `propext`, `Classical.choice` and `Quot.sound` are allowed. Lean executes source code and certificate commands. Use an isolated environment for other people's sources.

## Profile boundaries

* One `state` type `UInt`, then a non-argument reading method and a one-argument modification method `UInt`. In the change, `let n = …` is calculated, the above upper limit check is allowed, then the assignation and return of the result are carried out. The exact condition is given by [DSL.Cell.Shape](../../Hence/DSL/Cell.lean).
* The numbers in the model are natural, `uint256` is used on the ABI boundary. Subtraction with a negative result, dividing by zero and an unimaginable result lead to failure. Constants and expressions with `+`, `-`, `*`, `/` are supported, for which [planner](../../Hence/IR/Formula.lean) has found a way to get by with the available arithmetic blocks. For example, an arbitrary chain of multiplications with a large intermediate number may not compile. For a short installation code, the runtime length should be less than 256 bytes.
* By default, the compiler selects a compact dispatcher. For a reading selector with the last byte of `00`, such as `read89()`, a general variant with an explicit length check is used. Otherwise, a short request after adding zeros could match with a full selector. The general version can be included via `--standard`. Collision selectors stop assembly.
* [Certificate](../../Hence/Proof/Cell/Certified.lean) associates the deployment, entry classification, and runtime execution with the original declaration. The [Compact version](../../Hence/Proof/Cell/Tight/Certified.lean) proves the same properties at its prices. The area includes arbitrary calldata, static mode, lack of gas and state return in case of failure. The boundaries of the EVM model and the assumptions about the world are described in [main document](../../README.md).

## gas

Reading the compact version costs `61 + SLOAD` frame gas. Before writing, `P = SLOAD + inlineGas + C` is required, where `C` is equal to 82 for `plain` and 95 for `checked`. To successfully record at an acceptable result and allowed state change, `P + max(2301, SSTORE + 13)` gas is needed. In fact, before the refund, `P + SSTORE + 13` is debited. For the general variant, reading costs `83 + SLOAD`, and `C` equals 86. The price of the `SSTORE` takes into account that the slot is already warmed up by reading. The costs of the transaction itself and the refund limitation are accounted for separately.

```sh
python3 bench/toolchain.py
python3 bench/cell.py --check
python3 bench/report_cell.py
python3 bench/report_cell.py --offline
```

The last command works with packages already assembled without Anvil and network requests. It compares saved results, hashes of source and certificates, bytes, prices, returns and tables. When checking the unpacked release, add `--artifacts <directory-with-manifest.json>`.

[Summary](../../bench/results/cells.tsv) and [singular calls](../../bench/results/cells.calls.tsv) compare 17 configurations from [toolkit](../../bench/toolchain.py). In the summary, the minimum amount for each family is taken one configuration per group. Winnings are considered relative to the best price in each individual test. Examples Solidity and Lithe use the same arithmetic identities. Lithe is compiled for Prague, all comparisons are executed in Anvil Cancun. First, there is a sequence of transactions with the original zero, then check the explicitly exposed values of the slot, including unattainable for some state formulas.

[Threshold tests](../../bench/results/cells.admission.tsv) candidates compare a cold slot to a preheated slot through the access list. Two transactions are sent for each case. The first receives less than the threshold per unit of gas, the second receives exactly the threshold. The reason for the failure in the track, the slot value, the result, the logs and the debit of gas are checked. These measurements refer to two examples and selected scenarios.

On the saved run, the deployment cost 68 447 gas for Sample and 68 231 for CheckedSum, on 216 gas cheaper than the nearest configuration in both cases. Reading won 3 gases, successful upgrades of 4 and 1 respectively. Of the 84 rejections, the candidate won 72. For both contracts, requests from 0-3 bytes cost 27 gas more than the better result, reading from nonzero `msg.value` to 33, updating from nonzero `msg.value` to 54.
