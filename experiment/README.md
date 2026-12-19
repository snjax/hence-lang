# Three contracts from specification to EVM benchmarks

It's a local experiment. Deployable bytecode of three contracts, comparisons with standards and proof of individual properties are obtained. The main open question is how to obtain and verify an **whole** contract with a short specification. Here, the choice of algorithms, the implementation of most of the code, and the formulation of lemmas required manual work. It is impossible to include these builds in a real protocol on the basis of this experience.

The ERC-20 specification is entirely in [FixedToken.lean](FixedToken.lean). For it, the [proven](token/README.md) matches the constructor and all nine methods of the mathematical model on any finite call history with sufficient gas and no collisions of the used keys. [Proven creation code](token/creation.hex) rejects ETH. It takes up 1 107 bytes and requires 293 955 gas. The table below saves the original build with the constructor that accepted the ETH. Both install the same [runtime](dispatch/erc20.runtime.hex) size 999 bytes.

## Formal verification of exchangers

[Rounding up on an arbitrary history](rounding/README.md) is a separate experiment at the StableSwap level. In it, Lean tests the impact of balances on future exchanges, the isolated balance model, and the integer exact payout criterion. Launch through `./rounding/verify.sh`. The old specifications and bytecode remain the same.

[Verification of Curve accuracy and V1 execution](full/README.md) is reproduced by the `./full/verify.sh` command. In [specification Curve](full/Spec.lean), the tolerance of `4 + |r| / 10¹⁸` in normalized units before and after the exchange is given. The new [bytecode](full/curve.runtime.hex) checks both points. It takes 19 641 bytes. For the individual [366 byte search module](full/search.runtime.hex) obtained [proof of achievability](full/Solution.lean) in the specified area and [estimation of error with respect to the exact curve](full/Ideal.lean). The tables below show earlier builds without this check. The name of the `full` directory reflects the purpose of the experiment. End-to-end proof of all methods of both contracts has not yet been obtained.

[Interlayer experiment](ir/README.md) is reproduced by the `./ir/verify.sh` command. Both programs are based on Lean plans. Bytes and gas coincided with the previous optimized version. For V1, proof of creation, liquidity and routes are added. For Curve [Proved counterexample from PC 0 to answer](ir/Skew.lean) to tolerance 1 even with the free choice of the whole `D`. The full verification of both contracts remains open.

The mathematical conditions for the two pools are collected in [UniswapV1.lean](UniswapV1.lean) and [Curve3Pool.lean](Curve3Pool.lean). [report AMM](amm/README.md) separates proof of bytecode execution, formula compliance, assumptions about external tokens, and final checks. Lean tested the invariant for a series of direct exchanges V1 and [counterexample](amm/Precision.lean) to a single tolerance of Curve to one normalized unit. The check from the `experiment` directory is run by the `./verify.sh --amm` command.

## Results with entry check

For all 81 methods, [Lean checks out](Dispatch.lean) is executed from PC 0 to method body entry or empty `REVERT`. For Uniswap V1, `receive()` is separately allowed with empty data. Historical V1 sends in exchange and unknown selectors. The new build rejects unknown non-empty calls. Historical Vyper contracts and the new Solidity decoder have different rules for receiving data. The numbers refer to the same successful calls.

In pairs, first the original is indicated, then the build from [dispatch](dispatch/README.md). Gas on receipts of the local Anvil 1.8.1 with `--hardfork cancun` includes sending the transaction and data taking into account returns. [new-report](dispatch/summary.json) also provides SHA-256 files and remeasurements of previous builds. [Former report](summary.json) is saved for comparison.

| Contract | Runtime, byte | Creation bytes¹ | Gas deploy | Gas for successful calls² | Decline |
|---|---:|---:|---:|---:|---:|
| [ERC‑20](dispatch/erc20.gas.json) | 2 377 → 999 | 3 346 → 1 100 | 670 782 → 293 828 | 1 017 602: 972 151 for 32 | 4,47% |
| [Uniswap V1 Exchange](dispatch/uniswap.gas.json) | 12 440 → 4 568 | 12 468 → 4 580 | 2 734 471 → 1 037 337 | 1 618 712: 1 557 698 for 23 | 3,77% |
| [Curve 3pool](dispatch/curve.gas.json) | 21 199 → 19 173 | 21 711 → 19 685 | 4 853 946 → 4 422 487 | 2 418 528: 2 322 194 for 30 | 3,98% |

¹ The size of the artifact before adding the constructor's arguments. The deploy gas includes the actual transaction. For Uniswap, installing the token through `setup` is separate from the Exchange deploy.

² Each contract has its own load composition. The ERC-20 and Curve have some of the reads done with transactions. Calling through the RPC `eth_call` does not require payment. At a control call of a normal address with one byte `0xff`, the Anvil version gave the 21 040 gas even with the Cancun flag. Therefore, transferring the absolute cost of short failures to another environment requires separate verification.

| Operation. | standard | The result | Decline |
|---|---:|---:|---:|
| ERC-20, new recipient | 51 141 | 50 940 | 0,39% |
| ERC–20, the five normal operations | 224 551 | 223 595 | 0,43% |
| ERC-20, translated to himself | 26 441 | 25 847 | 2,25% |
| ERC-20, zero translation | 28 417 | 23 585 | 17,00% |
| Uniswap, ETH → token with a given input | 44 072 | 42 510 | 3,54% |
| Uniswap, token → token with a given output | 95 458 | 89 259 | 6,49% |
| Curve, quote DAI → USDC | 49 629 | 46 767 | 5,77% |
| Curve, exchange 1 000 DAI → USDC | 111 940 | 106 869 | 4,53% |
| Curve, unbalanced output | 146 120 | 134 319 | 8,08% |

The ERC–20 has a large share of the savings from zero transfers. An empty call costs 21 072 instead of 21 050. For Uniswap, on the six additional sets of reserves, all 228 operations were cheaper, the sum of 15 750 464 → 15 067 920. For the Curve with four expected reverts, the sum per 34 call was 2 632 674 → 2 486 460.

## How did the code come in

The following is a description of obtaining the original artifacts before replacing the dispatcher. The search in each subdirectory reproduces the previous build. [linker](dispatch/link.py) then replaces the input, recalculates the transitions, and updates the creation code. For new bytes, [script](dispatch/prove.py) transfers and validates local proofs at changed offsets.

- ERC–20 is [OpenZeppelin Contracts 5.4.0](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v5.4.0/contracts/token/ERC20/ERC20.sol) with a fixed emission of 10²⁴ minimum units. Of the six configurations of the standard, the cheapest in terms of the sum of successful calls was chosen. The most compact standard was occupied by 1 489 bytes, the gain in relation to it for the new version is 33%. The [Yul](erc20/Candidate.yul.in) specializes in constants, skips extra records, and reuses memory. From the Lean declaration, the issue, name, symbol, number of decimal places and error policy are taken. In [measurement](erc20/results.json) and [check-in](erc20/validation.json) on 91 scenario to build.
- Uniswap is [Published Exchange V1 Creation Code](https://github.com/Uniswap/v1-contracts/blob/c10c08d81d6114f694baa8bd32f555a40f6264da/bytecode/exchange.txt). [One computation record](Quotations.lean) is interpreted in Nat and printed in [Yul](generated/uniswap-prices.yul). [The rest of the code](uniswap/Exchange.yul.in) is written separately. All 34 methods, fallback, six types of events and nested calls are tested. In [search](uniswap/results.json), the variant with the lowest gas of the main series is chosen. A more compact variant on the 3 648 byte cost the 3 044 more gas in total.
- The Curve standard is [StableSwap3Pool.vy 2020 years](https://github.com/curvefi/curve-contract/blob/574f44027d089de0eac765f5a74ea5ae96aba968/contracts/pools/3pool/StableSwap3Pool.vy), assembled by Vyper 0.2.4. From Lean, three parameters are transmitted. [Transformation of source and instructions](curve/build.py) takes constant multipliers out of the loop, reduces arithmetic checks, and transfers the lock to transient storage. [Four builds](curve/results.json) is verified by 34 transactions, 144 quotes and 23 reads. The optimization phase of mathematics itself increased the code by 185 bytes. The greatest reduction was given by the transformation of instructions. [rightholder](curve/LICENSE.3pool) is in operation.

The choice is limited to the studied options, the global minimum gas is unknown. The Vyper standard has older instructions. The comparison shows the combined effect of specialization, manual code, compiler and EVM version. Measurements do not allow the whole result to be attributed to a declarative description. The Ethereum network was not used.

## How to Read the Specification

[FixedToken.lean](FixedToken.lean) has one block of `contract`. Only `external` enters the call table. `transfer` has two arguments. `Account(msg.sender)` connects the sender to the current frame. `transferFrom` has an explicit owner, and `msg.sender` spends its allowance.

| An announcement. | Meaning. |
|---|---|
| `entity Account(owner: address) { balance: Nat }` | The address identifies the account. The `balance` field stores the number for one account. |
| `relation limit(Account, Account): Nat` | A number for an ordered pair of accounts. It can be read and set to the left of `=`, `+=` and `-=`. |
| `transition move(src: Account, dst: Account, value: Nat)` | Internal translation restrictions common to `transfer` and `transferFrom`. The transition has no own assignment cell. |

When **everything** is created, the field and relationship values are zero until the constructor’s limitations are applied. This is true for arbitrary keys, including pairs that never meet in calls. In `FixedToken`, the constructor only sets the balance of the creator. If `constructor()` is omitted as a whole, only the zero state is allowed, provided that it satisfies the invariant. With a positive fixed emission, such a creation is impossible. For a normal call, the base is the state at the entry. There are no invoices and pairs in bytecode.

The first line is the invariant of the entire contract. The other two are taken from the `move` transition.

```lean
invariant sum(Account.balance) = supply

src.balance = ?
dst.balance += value
```

`?` represents an unknown natural number. All changes in one cell form one equation. If it has an `=`, the right side defines the base, otherwise the input value is the base. All `+=` and `-=` apply to the base, the flow is limited to the base. A cell can only have one base. The remaining fields are preserved. Reading through `let` captures the value at the input. The order of conditions determines the priority of errors, the order of events determines the order of logs.

In [ProtocolCore.lean](ProtocolCore.lean), it is proved that with the same input data, two acceptable solutions can differ only in cells with an explicit `= ?` (`Equations.agree`). For them, singularity can follow from other constraints. Zero values of missed keys when creating `Answer.initializes.default_zero` guarantees. The case without a constructor covers `empty_initialization`.

For example, in balance 7 and translation 3, invariant gives `? + 3 = 7`. In different accounts, the sender will have 4. If the accounts match, 3 will be added to the same 4 and the final balance will be 7. When translating 8, the equation `? + 8 = 7` has no solution in `Nat`, even for translation. [Conclusion of debit](token/Equations.lean) does not use a balance check. [Uniqueness of outcome](token/Certified.lean) is verified for the entire token. There is no summation in bytecode.

[Macros](Protocol.lean) creates Lean definitions and call tables. [Semantics](ProtocolCore.lean) specifies the admissibility of the state. [Import ABI](abi.py) reads [JSON](erc20/abi.json). Types `Account` and `Nat` in the input arguments correspond to `address` and `uint256`. Lean verifies signatures, method type, acceptable result type, events, errors, and completeness of the method set. The [Tethering](token/Binding.lean) verifies body selection and argument displacement with the dispatcher. Signature hashes are checked by [separately](token/ABI.lean).

### The importance of internal transition

The example from [DSL test](token/dsl_tests.py) shows how to remove permission and get its original value, which is used only in the test version of the token.

```lean
transition reset(owner: Account, spender: Account): Nat {
  let amount = limit(owner, spender)
  require amount >= 1 else ERC20InsufficientAllowance(spender, amount, 1)
  limit(owner, spender) = 0
  emit Approval(owner, spender, 0)
  return amount
}
```

In the body of the caller method, you can write `let released = reset(src, to)` and use `released` in the test and in the expression `value + released * 2`. Limits, checks, and `reset` events are included once. The assignment of `reset(src, to) = value` and the transition call to `view` are rejected. The internal `return` supports `Nat`, `+`, `*` and brackets are available for arithmetic. Linking the result through `let` is mandatory if the value is needed in the expression.

It is a prototype for a single entity with an address key, fields and binary relationships with values of `Nat` and one invariant sum. The generator uses a specialized Yul. The solution of equations, proofs, and coding of results are tied to a specific token. When changing the model, you need to recheck the certificate. The formulas of the exchanges remained in [Contracts.lean](Contracts.lean).

### What changes requires

The [no-require.sh](no-require.sh) removes the diagnosis of the shortage of funds in the temporary copy of the `FixedToken.lean`, rechecks the arithmetic lemmas and starts the build without a typed error. In all seven cases of lack of funds, a failure persists and 100 bytes of data errors disappear. [DSL tests](token/dsl_tests.py) separately double-check the debiting output for this edit. The complete bytecode theorem refers to the basic build with `ERC20InsufficientBalance`.

## What is formally established

General theorems are tested by the Lean kernel. In [output `#print axioms`](proofs.txt), only standard `propext`, `Classical.choice`, and `Quot.sound` are found for them. Reading bytes from the disk and parsing fragments occur during elaboration.

| Object | Approval and conditions |
|---|---|
| [Entry to ABI](dispatch/Instances.lean) | For any calldata bytes and call value, the dispatcher's execution result is equal to the selection of the entire list of methods and the limitations of static ABI. Details and trusted components are given in [report](dispatch/README.md). |
| [FixedToken, the whole history](token/Certified.lean) | Constructor, continuous execution with PC 0, both directions of equivalence of DSL actions, exact answers, typed errors and logs, saving emission and revert in [model of the used instructions](token/VM.lean). [Condition for keys](token/Keccak.lean) is tested on a finite set of participants in the history. |
| [ERC-20, relationships](TokenProofs.lean) | The exact match of the debit model and the transfer relationship, the case of the same accounts, the failure in case of shortage, the preservation of the issue on the list where both parties meet once. Updating permissions includes an infinite limit. |
| [ERC‑20, bytecode](TokenCode.lean) | For both builds, from entering the move function on PC 0x345 (formerly 0x2cd) to entering the event or error block. Non-zero addresses, split keys of two accounts and the sum of two different balances within the issue. Branch, recording and stack are checked at the event entry. |
| [Uniswap, mathematics](UniProofs.lean) | Rounding both prices, not decreasing the production of reserves, accruing and burning shares for an existing pool, and if you divide it accurately, the price of a given output still includes an additional unit. |
| [Uniswap, bytecode](UniCode.lean) | Two internal price calculations from PC 0x8a5 and 0x8f2 (formerly 0x585 and 0x5d2), including a common multiplication unit, before returning to the calling code. With positive inputs, allowable reserves and intermediate values placed in the word, the return number satisfies the conditions of price and product. |
| [Curve, arithmetic](curve/Lowering.lean) | Four templates ADD, SUB, MUL, DIV with checks for all input words. [code-mapping](curve/build.json) found 199 entries. Lean checks one sample of each species and a common handler, Python checks the remaining occurrences. |
| [Curve, fee](CurveProofs.lean) | With a general normalized result, before the fee, the allowable rate and the positive scale, the payment does not exceed the quotation and lags behind a maximum of one minimum unit of the output token. For the 1 000 DAI, the 999,599501 USDC quote, the 999,599500 USDC payout. |
| [Curve, tolerance](Surface.lean) and [72 points](Grid.lean) | For each combination of two states, six directions, and six sums, the nucleus tested the polynomial signs at the end of the interval. Continuity gives a material solution. Before and after a single integer D is used, in each three two coordinates are accurate, the third differs by a maximum of one normalized unit. Before the exchange, the error of the second coordinate is allowed, after the calculated reserve. Verification refers to virtual reserves before deducting the protective unit and fee. |

[Local model of opcodes](Fragment.lean) assumes the correct entry into the block, sufficient gas, stack stock, and record admissibility. Key hashing is abstracted. The proof is tied to bytes at fixed offsets. When the addresses of the instructions are shifted, the blocks link lemmas need to be updated. This is the real cost of small changes in this way of checking. Changing GT to LT in a copy of Curve’s arithmetic block breaks the proof that it checks the [curve/run.sh](curve/run.sh) script.

The **Full calls of a specific bytecode.** [Replay.lean](Replay.lean) runs the [Jaune](https://github.com/skbaek/jaune/tree/0f94f095e23802f6f9b0f09d276c642e31e2bb94) with selected states. 9 executions of ERC–20, 10 Uniswap and 4 Curve were tested, including token calls. Success or revert, exact bytes of response, order and content of logs, selected balances and slots are checked. Start at the frame boundary after ETH credit. Substituting the response, deleting the event, and replacing the final state with the original state are rejected. These end checks use `native_decide` with confidence in the Lean compiler. They are separated from the general proof.

For FixedToken, [39 comparisons to Jaune](token/CrossCheck.lean) and [91 step in Anvil](token/anvil.py) were additionally carried out with the OpenZeppelin standard. Separately checked the failure of the constructor in the transmission of 1 wei.

**Which stays open.** For FixedToken, there is no proof of equivalence to the instruction model of the full EVM, gas-scarcity behavior, and equivalence to all OpenZeppelin paths. For both exchangers, the creation and general theorem of the correspondence of a mathematical model on an arbitrary history with external calls remain. For V1, it will require linking liquidity operations and routes between pools to the state of all assets. For the Curve, [16 bodies](amm/coverage.json) is not yet associated with input from PC 0, including `exchange`. Checked lock capture in five methods and two Newton cycles. The release of the lock, the reading behavior during the exchange and the accuracy on the entire permissible area are open. The tolerance of one normalized unit at the output coordinate with fixed others is suitable for 72 examples above, but [broken at another entry](amm/Precision.lean).

## Reproduction

From the `experiment` directory, perform

```sh
./verify.sh          # Lean and replay of saved frames in the EVM
./verify.sh --full   # also rebuild and run all local benchmarks
```

You need Bash, Git, Python 3.10+, elan and Lean version from `lean-toolchain`. The [setup.sh](setup.sh) receives a fixed Jaune revision and a mathlib cache in the `.work` at its first launch. For measurements, [Anvil](https://getfoundry.sh/anvil/reference/) 1.8.1, solc 0.8.34 and uv are additionally required. By default, the solc binary is searched for in `~/.svm/0.8.34/solc-0.8.34`. You can point the way to `SOLC`. Vyper dependencies are set in a separate environment. Theorem verification output is stored in `.work/proofs.log`, final calls in `.work/finite.log`, repeated measurements in `.work/bench.log` and `.work/dispatch-bench.log`. Details on versions and state snapshots are in the README of each contract.
