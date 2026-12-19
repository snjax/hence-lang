# Method selection and calldata validation

[Summary](summary.json) contains gas on receipts and SHA-256 three versions of each contract. The [main-report](../README.md) shows comparisons with the originals. Here are changes to previous optimized builds on the same set of successful calls.

| ABI and junction map | Methods | Index for selector s | Maximum comparisons | Runtime, byte | Change in gas amount |
|---|---:|---|---:|---:|---:|
| [ERC‑20](erc20.json) | 9 | `s % 7` | 2 | 879 → 999 | -1 801 for 32 |
| [V1 Exchange](uniswap.json) | 34 | `(s >> 18) % 31` | 2 | 3 768 → 4 568 | +144 for 23 |
| [3pool](curve.json) | 38 | `(s >> 5) % 17` | 3 | 18 888 → 19 173 | -10 854 for 30 |

For ERC-20, there is an [pass-through](../token/README.md) with the same runtime. [Creation code](../token/creation.hex) for it additionally checks the `nonpayable`, which increases the size by 7 bytes and the flow rate when deploying gas on 127 relative to the stored build in this directory.

## Condition of admission

[Interface description](../Contracts.lean) imports ETH methods, types, and acceptability from [ABI](../generated/ABI.lean). The static types used by these three sets of external functions are fully listed in [importer](../abi.py). An unknown input type interrupts the generation. The `msg.value` value and data are taken from the current frame.

* For a normal call, the first four bytes must match the method selector. The data length in bytes is ≥ `4 + 32 × n`, where `n` is the number of words. The `uint256[3]` array is three consecutive words. Additional bytes are allowed.
* For `uint256`, any word is acceptable. For `address`, the older 96 bits are zero. For `bool`, only 0 and 1 are allowed. For `int128`, the older 128 bits repeat the sign bit.
* With `msg.value ≠ 0`, the method must be `payable`. Reading through regular CALL is allowed. The choice of method does not impose STATICCALL requirements for view.
* Only one special input is allowed, and the empty data in V1 stands for `receive()`. In the original V1, an unknown selector could also lead to an ETH exchange. In this build, unknown non-empty data leads to an empty REVERT. ERC-20 and 3pool also reject blank data.
* When the full four-byte selectors of two ads match, the build is interrupted. The sender does not pass the full text signature. An assumed other name with the same four bytes and valid arguments cannot be distinguished from the call data.

[specification ABI](https://docs.soliditylang.org/en/latest/abi-spec.html#function-selector) and [Solidity decoder](https://github.com/ethereum/solidity/blob/v0.8.34/libsolidity/codegen/ABIFunctions.cpp#L181-L206) are used to test behavior. The minimum length is checked by `tupleDecoder`. The rules for pointers, dynamic arrays, rows and arbitrary tuples lie outside these input types.

## How the proof is arranged

[Dispatch.lean](../Dispatch.lean) contains a separate mathematical definition of `valid` and the `spec` condition with a search throughout ABI. `valid_eq` determines the equivalence of the checklist to the original predicate. `oneTest` and `allTests` prove the semantics of bytes of checks. `search` proves consistent matching of full selectors, `lookup_eq` - saving the search result after filtering by index. The proof uses only the determinism of the formula.

For each runtime, the [Instances.lean](Instances.lean) reads bytes from the disk during elaboration. The reader passes the instructions from PC 0 and checks JUMPDEST by passing PUSH data. The Lean kernel checks the initial unit, all cells, exact transition addresses, check code, start addresses, and failure handler. For each assembly, the completeness of the binding to ABI, the absence of repeats of selectors and body addresses were checked. Theorem `entry` is quantified by any list of bytes and call value. The receiving path ends on the PC card with a stack from the selector or an empty stack when receiving. If you fail, REVERT is executed with zero length. The result of `invalid` is different from REVERT. The four steps of the `run` signify four blocks, which are enough even for the path through argument verification to the common error handler.

[Theorem `reject_iff`](Classification.lean) sets out the rejection criteria directly. A revert is equivalent to the absence of a permitted receive and the only suitable method with valid arguments. In the `classified` definition, there is no index calculation, first match search, or body addresses. The theorem is applied separately to each of the four builds.

General theorems and specific certificates use only standard Lean axioms. Keccak’s signature computation in [Selectors.lean](Selectors.lean) uses Jaune and `native_decide` separately. Selectors also independently calculate solc. Importing JSON, extracting bytes, and binding body tags to old branches by the linker remain trusted. Updating labels does not in itself prove the semantics of the body.

The model covers a subset of instructions before handing over control with sufficient gas. Five pairs of constant PUSH with MSTORE in the prologue of 3pool are recognized as records without influencing the choice of method. Memory is not read before the control transfer. The theorem does not describe the contents of the memory at the input to the body, the gas cost, the interpretation of arguments within the body, the semantics of all methods, or the equivalence of the full EVM model itself. [Script](prove.py) repeats previous proof of individual sites at new biases.

## Search and measurement

[Component](link.py) works with the fixed input artifacts of this experiment. It retrieves old tags, replaces dispatchers, removes some of the duplicate checks and recalculates offsets. It's specialized code. For example, the fee constant V1 997 coincided with one of the transition addresses, so the types of operands here had to be distinguished manually.

The `((s × a) >> b) % m` family search uses odd factors of 1...255 and shifts to 31 bits. The idea of shifting the work is described in [Thorup](https://courses.cs.washington.edu/courses/csep521/21wi/readings/Thorup.pdf). For each capacity of 1...3, modules are checked from the rounded up ratio of the number of methods to capacity to twice the number of methods with a cut-off at the lower limit of cost. With non-zero multiplier work, positive changes are considered. In each cell, there is a complete comparison with each candidate and an unconditional rejection at the end. The step between the cells is fixed, the voids are supplemented by STOP after REVERT.

To select, an estimate of the additional gas is used at an equal frequency of methods plus the table size and optional operations divided by 20. Weight is chosen as a heuristic. An additional comparison is worth 22 gas. In all three cases, the multiplier 1 won, so MUL is absent when calculating the index. Multiplication by cell size is maintained. The ERC-20 also found a collision-free variant among known selectors, with the 17 shift and the 14 module. He would have demanded another 31 bytes. The global optimum has not been established.

[Comparison with Solidity](differential.py) compiles [check-up](oracle.py) via solc 0.8.34, via IR, runs 200, Cancun. Each function returns the ABI encoding of all arguments to be used. On the Anvil track for exact executable bytes, the first reached body address is checked, and if a failure occurs, the empty REVERT. The inputs cover each method, each cell with a foreign selector, short queries, tails, ETH values, and type boundaries. [Outcome](differential.json) – 324 valid and 331 rejected call. [Negative control](mutation.py) changes one byte of selector, address, size, and address verification in individual copies. All four proofs must stop passing.

From the `experiment` directory, `./verify.sh` and `./verify.sh --full` are launched. The second option also reassembles artifacts from previous experiences, validates the solc solution, and repeats all measurements. To repeat only measurements of the new input, `./dispatch/bench.sh` is available after the environment is prepared. A routine launch checks for matching artifacts. Explicit regeneration uses `python3 dispatch/oracle.py --write` and `python3 dispatch/prove.py --write`. The measurement results are stored separately.
