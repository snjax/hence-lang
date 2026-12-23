# Pool history check

In [traders.json](traders.json), the liquidity provider 301 creates a pool and both tokens. He contributes 1000 A and 2000 B. He then deposits another 100 A and 200 B for 100 shares, redeems those shares and transfers the tokens to two traders. 302 exchanges 30 A for 58 B, 303 exchanges 50 B for 25 A. Then there are four failed calls and reading reserves and balance sheets.

From the root of the repository perform

```sh
python3 scripts/test_liquidity_trace.py
python3 scripts/liquidity_trace.py examples/liquidity/traders.json
```

The first command runs quick format tests. The second collects dependencies, creates and validates the Lean module, repeats the `leanchecker` test module, then executes bytecode in the project interpreter. The results are recorded in `.work/LiquidityTrace`. The directory can be changed via `--output`.

## What's tested

* `LiquidityTrace.lean` lists specific calls, including sender and gas. Lemma `ready` proves `preflight = true` through `decide +kernel`. Specifically, the kernel calculates Keccak for the affected cells and checks for no collisions on that history. Time and memory depend on the number of calls and addresses.
* The `checked` theorem specializes [preflight_sound](../../Hence/Liquidity/HistoryWorld.lean) for three deployments and a call list. The `replay` theorem guarantees the existence of the result `Creation.execute`, the correspondence of the steps of the specification and the relationship of the final state with the mathematical model. Only standard axioms Lean `propext`, `Classical.choice`, `Quot.sound` are allowed.
* In `receipts.json` are the results of a separate execution of `Creation.execute`. The script compares addresses, mode, gas, calldata and the expectations specified in JSON. The exact numbers in this report are obtained by the interpreter. In the type of theorem `replay`, the numbers themselves are not included in the report.

The example includes 19 top-level calls and 11 nested calls. At an inflated minimum, the exchange is rejected without calling the token. After the allowance is exhausted, the A token rejects `transferFrom`, the pool reverts the parental call. Attempting static exchange and reading with 100 units of gas give exceptions. The latest requests return the reserves of 1005 A and 1992 B and received by traders 58 B and 25 A.

## Proof of accurate results

To include numbers and outcomes from the report in the theorem, run

```sh
python3 scripts/liquidity_trace.py examples/liquidity/traders.json --receipts
```

The `.work/LiquidityReceipts` directory will include both Lean and `receipts.json` modules. The script checks each module through `lean --trust=0` and `leanchecker`. For the second module, it converts the report into an `reported` list, and the user's initial expectations into a separate `requested` list.

For the 19 calls, the second module required about 5 GB of memory and 77 seconds of CPU time, rechecking another 70 seconds. This is measured from the `LEAN_NUM_THREADS=1` beyond the baseline `LiquidityTrace` check.

Run `python3 scripts/check.py --bundle` to verify the trace and write `.work/LiquidityTrace`. At the [historical benchmark revision](../../bench/README.md#reproduce-the-historical-inputs), the [research archive](../../scripts/release.py) includes both Lean files and the report in `artifacts/LiquidityTrace`. Its `artifacts/manifest.json` records the checked files under `traces.LiquidityTrace`. Export checks their SHA-256 digests against the run. Independent verification rebuilds the results from the selected Git revision and compares the files.

There are three statements in [LiquidityReceipts.lean](../../scripts/LiquidityReceipts.lean.in).

* `meets` checks list lengths, expected `expect` results, and `children` order. The field skip leaves it free only in this check. The explicit `"children": []` requires no nested calls.
* `concrete` proves by kernel computing that the deployments and all calls in `Creation.execute` give `reported`. For each input, the type of completion, bytes of response or revert, the remaining gas, and the number of log entries are recorded. For each enclosed call, the entire frame is recorded, including the calldata and gas, its outcome and the remaining gas. Events themselves are not included in this list.
* `Hence.Liquidity.Trace.receipts` associates both equations with `replay` for the same execution. For example, `reported` has `.returned (EVM.write 32 58)` for the first exchange, both `.reverted []` and two `.exception` outcomes. End reads of reserves and balances are on the same list.

To speed up calculations, [sub-module](../../scripts/LiquidityCache.lean.in) packs bytecode into a number and computes the opcode and the PUSH argument without bypassing the list to the current PC. The script extracts instruction handlers from `EVM.step`. The `decoded_is` equality is verified through `rfl`, then `series_is` proves a match with the original interpreter for any history. Verification remains in the Lean core without `native_decide`. This proof applies to specific calls from `LiquidityTrace.lean`. Reading JSON and translating its fields into Lean source code is done by Python.

## Format

Specify the numerical `creator` and, if necessary, `deployGas` (by default, 1000000 for each of the three deployments). In `calls`, each element describes a separate input with zero `msg.value`, a new list of hot addresses and slots, and a stored constant state. This is a frame gas without a base transaction price. Addresses are profiled. Address calculation via CREATE is not included in the example.

```json
{"sender": 302, "target": "pool", "method": "swapA", "args": [30, 1], "expect": 58, "children": ["A", "B"]}
```

* `sender`, `target`, and `method` are mandatory. Targets `pool`, `A`, `B` have addresses 256, 30, and 40. Methods [pool](../../Hence/DSL/Contracts/Liquidity.lean) and [token](../../Hence/DSL/Examples/Token.lean) are acceptable. Arguments `args` are in the order of ABI. Addresses should be placed in 160 bits, sums in 256 bits.
* By default, `args` is `[]`, `gas` is 300000, `static` is `false`.
* The optional `expect` takes a number for one 32-byte word, a string `0x…` for arbitrary bytes of a successful answer, `empty` for empty success, `revert` for empty revert or `exception` for exclusion. The `children` field specifies the expected order of the objectives of the nested calls.

For a negative test, replace `sender` with 256 in the first call. Direct entry into the token on behalf of the pool is prohibited by this profile. The `ready` test must end in error. Replacing 58 with 59 in `expect` leaves the input in `replay` the same. The script will reject such a request when compared to Python. In `--receipts` mode, even bypassing the comparison, the kernel will reject the changed expectation in `meets`. If you fake the report at the same time, the false equality in `concrete` will not pass either.

A separate `python3 scripts/test_liquidity_receipts.py` test examines both cases of substitution directly in Lean on a short example of insufficient gas.
