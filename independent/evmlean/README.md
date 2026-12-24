# Comparing bytecode with EVMLean

> **A record.** 19 of the 96 Lean files here import modules of the engines before [Core](../../design/Core.md), which are no longer in this repository. Run the comparison in [0.1.0-alpha.3](https://github.com/snjax/hence-lang/tree/v0.1.0-alpha.3/independent/evmlean).

The bridge compares a local interpreter to an Cancun independent interpreter from [EVMLean](https://github.com/lefterislazar/EVMLean/tree/771bd5bfa1043f8bfec69bba2f6f4c71e12fdcc0). For ERC–20 and clean libraries, the full path of the constructor and published code is checked. V1 has tested the execution of all published code with two tokens, Stable has individual arithmetic blocks.

## ERC‑20

To verify [runtime](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/token.runtime.hex) and [initcode](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/token.creation.hex) tokens, run from the root of the repository

```sh
python3 -B independent/evmlean/run.py --token
```

The script checks each byte literal twice. [Generator](tokenproof.py) builds proof of execution for 709 byte runtime and 806 byte initcode. [TokenLiteral.lean](TokenLiteral.lean) then requires the Lean kernel to match these arrays exactly with bytes from [Token.Certified](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Token/Certified.lean) and [Token.Creation](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Token/Creation.lean) certificates. A successful test yields the following theorems in the namespace `Hence.Bridge`.

* `Slots.Token.Runtime.equivalent` and `Slots.Token.Creation.equivalent` compare the two interpreters. In the initial state of [Pure.Entry](Pure.lean), it is additionally required that the storage owner’s account be present in the EVMLean card. [Slots.projected](Slots.lean) then gives an initial view of the storage. These theorems cover any calldata and value, available gas, STATIC mode, and arbitrary storage content. Both branches of each JUMPI, all 32 of the computational transition index, and both JUMPDEST tables are checked. [Scan.lean](Scan.lean) proves the equivalence of accelerated bypass of `Ethereum.EVM.D_J`.
* [ERC20.classified](TokenLiteral.lean) connects the execution in EVMLean to [DSL token](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/Examples/Token.lean). For each input, either the ABI error fails or the only method out of nine has been tested. In the latter case, a single result and state according to the specification, the corresponding bytes of the response or error, the events and the gas threshold are set. [TokenLink.lean](TokenLink.lean) conditions include the attainability of DSL state, the representation of selected keys, and [Covers](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Token/Certified.lean) for readable and variable cells. The requirements for separating physical slots are seen in this premise. Keccak's global injection is missing in the proof.
* [ERC20.initializes](TokenLiteral.lean) associates the fresh frame of creation with `Token.initializes`, including the initial emission, Transfer log, bytes of the published program, non-zero value failure and gas shortage. The external transaction price and code retention fee remain outside the frame.
* [ERC20.effective](TokenState.lean) applies to a specific `Ethereum.State`. The starting account, balance and allowance are read directly from the EVMLean card, and the sender and calldata are taken from the frame. For each `Sat256` budget, the successful branch gives the actual EVMLean state, in which all the observed keys represent the achievable version of the DSL model, and maps the log to the model events. `Report` describes failures, static disruption, and gas shortages separately.
* [ERC20.activate](TokenCreate.lean) applies to a fresh creation frame with empty storage, a recording permission flag, and an owner in `createdAccounts`. If successful, it establishes the attainability of the initial model, the log compliance, the return runtime, and the necessary and sufficient condition for each cell to be represented. It requires sharing with the physical slot the initial emission for each other key.
* [Keccak.agrees](Hash.lean) establishes the equality of hashes for an arbitrary string of bytes. [Block absorption](Absorb.lean) takes into account both the end of 0x81 with the remaining 135 bytes, and the additional block at multiples of 136 lengths. The [Reshuffle](Permute.lean) checks the 24 round with the transition from packed integer to 25 bands on the 64 bit. `Keccak.abi` transfers the equality to the four highest bytes of the UTF-8 signature hash. [HashStep.lean](HashStep.lean) uses the special case of 64 bytes for each KECCAK256 instruction in the token.

[Slots.Matches](Stateful.lean) requires a matching of data and a remainder of gas. The [Mirror](Slots.lean) maps all of the owner’s slots, hot keys, log and gas return counter. [Outside](Effects.lean) captures other accounts, their heated keys, owner metadata, environment and other fields of the transaction substatus. The return meter is type `Int` in the local machine and `UInt256` in the EVMLean. Equality is compared in module 2²⁵⁶, and `Refund.exact` removes module in the range from 0 to 2²⁵⁶ − 1. This comparison does not calculate the final return of the transaction gas.

At REVERT, the data and the remaining gas are checked. When excluded, EVMLean must report a gas shortage or static disruption. In both cases, the local machine is obliged to return the original storage, and the external interpreter completes the frame without a new state. Exhaustion of the interpreter fuel is excluded at the number of steps above the gas budget. Unsupported opcode cannot satisfy `Matches`.

## ERC–20 nested calls and V1 pool boundary

The `--token` command also verifies messages without translating ETH to an installed bytecode token. The [Slots.Message.execute](Message.lean) matches the `Storage.run` with the `Ethereum.EVM.Ξ` frame and the `Ethereum.EVM.Θ` call. When successful, the modified slots, the log, the response bytes and the remaining gas match. REVERT restores the account card and sub-status at the time of entering the child frame, returning the data and the gas balance. The exception restores the same data states, returns an empty answer and spends the entire subsidiary budget. [ERC20.message](TokenMessage.lean) transfers to these messages the classification of all nine token methods and invalid requests with the same terms `Reachable`, `Resident` and `Covers`.

[ERC20.call and ERC20.staticcall](TokenCall.lean) applies to a particular step `Xstep`. The top of the stack contains all available gas, destination address, zero value for CALL, offset and input length in memory, response offset 0, and 32 limit byte. Both windows are already placed in active memory, stack height is acceptable. As a result of the step, the stack, PC, gas expended, the copied part of the response, the full RETURNDATA data, the account map and the substatus are specified. Take into account the warming of the address for 100 or 2600 gas, the transmission of gas through EIP-150, the lack of gas of the parent and failure due to depth. If the child refuses, the address remains warmed up. For an individual case, `ERC20.staticBalance` is sufficient to present the requested balance. A successful `balanceOf` consumes 173 gas plus the price of SLOAD.

[ERC20.Pool.dispatch](PoolDispatch.lean) checks `Ethereum.EVM.X` for all inputs with PC 0 at random gas and calldata shorter than 2²⁵⁶ bytes. Even for a read-only call, the code owner’s TLOAD slot 0 is first checked. When the lock is set or the input is non-zero, the flow rate on the empty REVERT is 125 gas. In other cases, 120 gas and [dispatcher](PoolRouter.lean) are paid for five bits of the selector, including a comparison of the full selector, the minimum length and the top bits of the address in balanceOf. The theorem gives a single [Decodes](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/V1/Dispatch.lean) method and the state of the first byte of the body or the exact failure. In all cases, when there is a shortage of gas, we get OutOfGass.

[ERC20.Pool.Ready.span](TokenSite.lean) deploys two instructions from [V1.code](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/V1/Code.lean) to `Ethereum.EVM.X` and returns the sequel with an arbitrary number of steps remaining. If there is a lack of gas for these instructions, the result is an exception. The Lean core requires the entire `V1.code` literal to match with [v1.runtime.hex](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/v1.runtime.hex).

| PC for GAS - CALL | Method of token | Who is being challenged? |
|---|---|---|
| 332 → 333 | transferFrom | 30 at seed |
| 372 → 373 | transferFrom | 40 at seed |
| 631 → 632 | transferFrom | 30 or 40 when exchanged |
| 671 → 672 | transfer | 40 or 30 when exchanged |

`Ready` prefixes the 256 pool address before GAS, the installed code of both tokens, the [V1.Packet](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/V1/Packet.lean) data and stack, four active memory words, and the allowable amount. `Ready.dispatch` connects the arguments and sender address transmitted to the token to DSL. When entering the child frame, `Ready.moves` checks the canonical true, events and immutability of extraneous slots with sufficient gas. The `Ready.refused` checks for error encoding, static disruption and gas shortage. `Ready.isolated` retains both installed codes and fully retains the pool and second token accounts, including transient storage.

[Ready.validate](TokenAfter.lean) continues to run in EVMLean from GAS until the answer is checked. With a calldata pool length of less than 2²⁵⁶ and a recursion reserve above the gas, all budgets are covered. The pool allows continuation at successful status CALL, response length from 32 bytes and first word 1. Testing consumes 41 gas. In the event of failure, the pool spends 46 gas on inspection and an empty REVERT. Lack of gas on any branch leads to exclusion.

[Ready.passes and Ready.fails](TokenPass.lean) associates this test with the execution of the token. If DSL allows a transfer, then after CALL is executed, the condition is true precisely at the available depth and sufficient child budget. In this case, the remaining pool gas, memory, applied state and token log are checked. If the DSL fails, the test is always false. To communicate with DSL, the same conditions are used on the visible slots and token state as for Ready.dispatch.

The [Ready.pair](TokenPair.lean) checks both calls in a row. Link.seed checks the preparation of the second transferFrom calldata to PC 349...371 for 36 gas. Link.trade checks the preparation of the transfer with a value from the stack and the choice of a second coin for both directions on the PC 648...670 for the 39 gas. The conditions for entering the second CALL are proved by the result of the first and intermediate instructions. If both tests pass, a sequel with an PC 389 or 688 gets an updated log, accurate memory, and remaining gas. If an early error occurs, the execution ends with an empty REVERT or an exception.

The [Pool.complete](PoolComplete.lean) tests all nine V1 methods from PC 0 to completion, including the achievability of Ready conditions, price calculation, two CALLs, entries, logs, and lock removal. Requires installed token images at 30 and 40, pool address 256, StorageRep and reserves at most 10²⁴. The STATICCALL has been tested separately.

[Pool.message](PoolMessage.lean) raises the result to  ⁇  and θ for a zero-value call at the specified address. In case of any error, the entire incoming account card and log are restored. In particular, the first translation is also canceled if the second translation or the recording after it is mistaken. If successful, [Classified.closed](PoolClosed.lean) guarantees the preservation of both token images and the deletion of the lock. The budget starts at entry to  ⁇, with no overhead of the calling code and transaction fees.

[Pool.ensemble](PoolSound.lean) associates the actual result  ⁇  and θ with the DSL pool and both ERC-20. Pool.message is supplemented with [Agreement](PoolModel.lean) and [Tracks](PoolAssets.lean). The first presupposition requires the coverage of reserves with tokens, invariants, and the correspondence of the observed cells of both tokens to their DSL states. The second includes the sender and pool balances and the allowance of the sender pool. The difference between the affected slots among the observed cells is checked as an explicit condition. Global injection of Keccak is not expected.

Each success corresponds to exactly one ABI method. Proved the admissibility of transition to DSL, exact bytes of the response, matching logs in order of execution and recovery Agreement. For recording transactions, both transfers from the pool trail have been verified, including token events prior to the pool event. The excess balance of the pool over the reserve of each coin is maintained. The revert restores the entire account card and log.

[Pool.progress](PoolLive.lean) proves the opposite direction for each of the nine methods. It requires a uniquely decoded input, free locking, and a valid successful transition of all affected DSL contracts. For recording, you additionally need a pool frame depth less than 1024. [Realizable](PoolAllowed.lean) checks the allowance of translations on mathematical states. The success of both nested CALL follows from the execution of bytecode in EVMLean. The result includes an actual successful response at levels  ⁇  and θ, delocking, logging, and a new agreed state.

For reading, `required` is the exact price of the method. 143 102 units of gas are added to the cost of input checks and calculation. This includes [two-challenge](PoolBudget.lean) with the 63/64 rule, address warm-up, answer checks, and [finishing-up](PoolReserve.lean). The [Pool.required_le](PoolCap.lean) gives an overall sufficient 146 000 unit boundary at the input to the pool frame, even with cold slots. The actual cost depends on entry and condition.

## Clean libraries

To link the newly assembled DSL certificates of one method and four methods to EVMLean, run from the root of the repository.

```sh
python3 scripts/formula.py examples/Weighted.hence
python3 scripts/library.py examples/libraries/PoolMath.hence --output .work/HashMath
python3 -B independent/evmlean/run.py --package .work/Weighted --package .work/HashMath
```

For each contract, two general statements in the `Hence.Bridge.Pure.<contractName>` namespace are verified: the contract name in the `HashMath` directory is `PoolMath`.

* `linked` combines an DSL certificate from `Certificate.lean` with two proofs of execution in EVMLean. Lean requires the exact match of both byte literals. When successful, the builder returns the entire runtime. The cost of the transaction of creating and saving the code in this part of the reconciliation is not involved.
* `classified` proves that the input either does not correspond to any function ABI, or corresponds to a single function with the result defined by `c.admits`. In both cases, the answer and the gas cost are known. An error in the arithmetic of the recognized method may cost differently than an incorrect selector. The wording is given in [Single.lean](Single.lean) and [Multiple.lean](Multiple.lean).

The `--package` validation uses the DSL built into the transferred Lean certificate. To check with the original `.hence` file, run the same generator command with the `--check` flag. Packages in a single launch must have different contract names. To match only two machines with `runtime.hex` and `creation.hex` files, replace `--package` with `--bytes`.

[Pure.Entry](Pure.lean) specifies PC 0, empty stack and memory, zero active words, set bytecode, and calldata length less than 2²⁵⁶. Inputs include arbitrary translation value, short queries, tails, and arbitrary gas. For any recursion boundary above the gas, [Pure.Equivalent](Pure.lean) binds `EVM.run` to `Ethereum.EVM.X`. When successful, the bytes and the gas balance match, and the account card, transaction sub-status, and environment are saved. For REVERT, the data and the remaining gas are the same. The exception should mean a shortage of gas. Exhaustion of recursion and unsupported opcode are not suitable.

[Generator](prove.py) builds proof for acyclic programs. Lean checks [Reading calldata with addition of zeros](Encoding.lean), [opcode](Inputs.lean), [both branches of JUMPI](Branches.lean), [finite set of addresses of computed JUMP](Table.lean), [copying the code suffix into empty memory](Copy.lean) and [MSTORE, MSIZE, RETURN and REVERT](Output.lean). For the calculated transition, the generator supports a mask of up to eight bits and up to four end addresses. To return data, it supports fully prepared memory from zero bias.

## STATICCALL to a clean library

For `LibraryABI.Certified`-certified packages, the `--package` command further validates three statements. For example, above, they are in `Hence.Bridge.Pure.PoolMath`. Each of the four functions can be selected using the client’s only public method. The proof is parameterized by the installed library address and the function selector, including arbitrary bytes inside `PUSH20` and `PUSH4`.

* The [staticcall](StaticWorld.lean) matches the `Ethereum.EVM.Xstep` step with the [LibraryCall.next](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Proof/LibraryCall.lean). The entry stack is `[gas, target, 0, 68, 0, 32]`. After a successful step, PC, stack, remaining gas, memory with up to three words, response data, account map, environment and substatus are checked. [StaticStep.lean](StaticStep.lean) covers both the output of the result and the zero status when the child frame fails or exceeds depth. With a lack of gas for the opcode itself, both machines interrupt the current frame.
* The [client](Client.lean) starts with the PC 0 and associates the full execution of the [LibraryClient.runtime](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Proof/LibraryClient.lean) in both machines with a single `LibraryClient.report`. The client checks the zero value, selector and length of the calldata from 68 bytes. Tail's fine. The first 68 bytes are transmitted to the library. If the client refuses, the client reverts with empty data or exhausts gas.
* [frameReceipt](ClientFrame.lean) applies the same calculation to a fresh frame of `Ethereum.EVM.Ξ` without hypotheses about the state of the local interpreter. The result and the remaining gas, including REVERT and exclusion, shall be checked. A successful response from 32 bytes is equivalent to the simultaneous fulfillment of ABI conditions, the successful result of `lib.admits` in a static context with the client address as the sender, sufficient gas in both frames and acceptable depth. If successful, the account map is saved, and the substatus is changed only by adding the library address to the heated ones.

Failure to call costs 51 gas. 89 gas is used to request STATICCALL correctly, and 100 or 2600 gas is available. The subsidiary budget is limited to EIP-150. After debiting the consumption of the child frame, you need another 19 gas for a successful return or 18 gas for a revert.

These statements refer to a short client of 67 bytes. The length of a successful answer follows from the verified library code. [Installed](Static.lean) requires the exact matching of its bytes in the EVMLean account card and excludes Cancun precompiles. The client constructor, the dynamic response width test variant, arbitrary external contracts, CALL and DELEGATECALL remain outside the scope of this proof.

## Arithmetic blocks Stable

[Proof of Stable](Stable.lean) connects the actual runtime snippet to Cancun's [EVMLean](https://github.com/lefterislazar/EVMLean/tree/771bd5bfa1043f8bfec69bba2f6f4c71e12fdcc0) interpreter, and checks all eight places to compute the full product of two 256-bit numbers in [Stable.code](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Stable/Code.lean).

| Initial PC | Instruction | Price. | Stack to | Stack after |
|---|---:|---:|---|---|
| 745, 894, 1370, 1406, 1476, 1504, 1523, 1547 | 15 | 51 gas | `x, y, …` | `⌊xy / 2²⁵⁶⌋, xy % 2²⁵⁶, …` |

Theorem `Hence.Bridge.stableProduct` assumes an arbitrary state of EVMLean with this code, PC, and stack. Up to 1019 words are allowed in the tail of the stack, as five words lie on top of the tail. The input operands are automatically limited to the word type EVMLean. The state of memory is arbitrary. With a gas supply from the 51, both models reach the PC + 15 with a preserved tail and memory. On a smaller budget, both complete the execution with the error of a lack of gas inside the fragment. The wording about a non-terminal block does not include the remainder of the Stable call.

## How to check

Run the repository root

```sh
python3 independent/evmlean/inventory.py
python3 independent/evmlean/run.py
```

The first script works locally. The second without arguments checks the [byte pairing](examples.json) for Weighted and the three variants of the PoolMath Manager. The second builder needs Python 3.10+, Git, elan, and a network to download the fixed version of EVMLean and packages from its `lake-manifest.json`. In the test environment, the `.work/evmlean` cache took about 3.4 GB. The script uses Lean 4.36.0 from Project EVMLean, copies the required Hence source modules unmodified to a temporary folder, and compiles them together with the bridge. The main build on the Lean 4.35.0 remains separate. Comparison of Lean versions outside of this check.

The [Audit.lean](Audit.lean) sets common roots. Script adds the roots of every contract being audited. The script rejects all axioms outside of `propext`, `Classical.choice`, and `Quot.sound`. It then runs the `leanchecker` separately for each bridge module and generated proofs. When several modules were loaded simultaneously into a single process, Lean 4.36.0 failed.

## What's testing the Lean

* [Word.lean](Word.lean) connects the arithmetic over `Nat` to `Ethereum.UInt256`. Included are zero divisors, overflow, large shifts, byte extraction and the full intermediate result of `MULMOD`.
* The [Frame.lean](Frame.lean) takes the code, PC, stack, and memory from the EVMLean state and links the byte reading in both models.
* [Step.lean](Step.lean) proves `aligned` for 30 opcodes with a sufficient number of words on the stack. [EVM.step](../../Hence/EVM/Machine.lean) transition is checked and [Xstep](https://github.com/lefterislazar/EVMLean/blob/771bd5bfa1043f8bfec69bba2f6f4c71e12fdcc0/Ethereum/Semantics.lean#L721) result is checked with decoding, price, gas shortage and stack overflow check. [external lemmas by opcode](https://github.com/lefterislazar/EVMLean/blob/771bd5bfa1043f8bfec69bba2f6f4c71e12fdcc0/Ethereum/Theory/OpcodeLemmas.lean) is used.
* The [Block.lean](Block.lean) accepts a local `Block` certificate with a stack length limit at each step. This is followed by ordinary `EVM.Path` and `Block.transfer` theorem for code shorter than 2²⁵⁶ bytes. When successful, `Reached` captures every actual step of `Xstep`. In each machine, you can continue execution from the resulting boundary with an arbitrary additional number of steps of the interpreter.

## Boundaries of verification

[Inventory](inventory.py) linearly parses 10 pairs of `.hex` files from `backend/` and `Hence/Upgrade/`. The exact runtime suffix is removed from the creation code, then runtime is disassembled separately. `PUSH` data is being passed. The script compares bytes of Stable with literal Lean and full multiplication positions with `productSites`. In the table, the number of entries includes potentially unattainable instructions. For arithmetic and stack operations, membership of `Supported` is taken into account, even if the particular state of entry has yet to be substantiated.

| Group | Various opcodes | Positions |
|---|---:|---:|
| Verified in `aligned` | 29 | 1631 |
| Other `EVM.step` opcodes | 21 | 1898 |
| Storage layer | 7 | 180 |
| Layer of intercontract calls | 9 | 97 |
| Totally. | 66 | 3806 |

`aligned` also has `MOD`, which is not found in these files. Partitioning into local layers in Python serves as a review. The validated input stack execution coverage is proved in Lean separately for each block. The overall reconciliation of intercontract calls, other storage contracts, random memory, cycles, and the EVMLean model itself’s compliance with the Ethereum consensus remains open.
