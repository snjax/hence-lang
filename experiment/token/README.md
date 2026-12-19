# FixedToken proofs

The entire contract is in [FixedToken.lean](../FixedToken.lean). The final theorem [`Fixed.Certificate.complete`](Certified.lean) connects it to the creation code and all nine methods. [Equations](Equations.lean) derives debits from `= ?`, `+=`, and general invariant. [ABI binding](Binding.lean) compares public methods with dispatcher and observed responses with execution. [Formulas for transitions](../TokenProofs.lean) and [branching](Model.lean) serve as intermediate definitions in the proof.

| Artifact | byte | SHA-256 decoded bytes |
|---|---:|---|
| [Creation code](creation.hex) | 1 107 | `8531f495d7f2f4b43798544aad3bf530b33087b365c235664ea3aca2f9775120` |
| [Executable code](../dispatch/erc20.runtime.hex) | 999 | `35a958a01d0b871cdd5bda310ba872d671fb469625af985e1fa8fbabd1c7d3bf` |

## What theorem says

At a non-zero-sum ETH, creation ends with an empty `REVERT`. At zero sum and zero address, `ERC20InvalidReceiver(0)` returns. In other cases, the contract specifies the specified runtime, credits the creator 10²⁴ units, leaves the remaining slots zero and issues one `Transfer(0, creator, 10²⁴)`. For this conclusion, the hash condition is not required.

`FixedToken.initializes` is formed from the contract declaration. The entry of the constructor is the address of the creator. All reads and equations start with zeros in [general rule DSL](../ProtocolCore.lean). [Theorem `creation_state`](Certified.lean) proves that the `minted sender` book is acceptable for successful deployment. In [language-test](dsl_tests.py), the addition of the field, the constructor's pass and the result of the internal transition are separately checked. Contract variants from these tests are not included in the bytecode FixedToken certificate.

After successful creation, **any finite sequence of frames** is considered with arbitrary calldata bytes, calling the address, the sum of ETH, and a feature of static context. When condition `layoutOK` below is met, each frame satisfies [`Matches`](Certified.lean), including [`Verified`](Complete.lean). The next frame receives the actual storage of the previous one, including unsuccessful calls.

* `unique` proves the existence and uniqueness of an acceptable result when frame checks and constraints resolve a call. `bytes` compares the observed outcome with the response obtained from DSL.
* The `exact` proves both directions. For any final state of the model, the action of DSL allows exactly such a transition if and only if the execution is successful and the final storage represents that state. Empty implementation, which always fails, does not satisfy this requirement.
* `exact_bytes` captures the outcome, complete bytes of the response, and a complete log list, including address, topics, and data. For each successful call, equality covers the entire storage function. `name`, `symbol`, `decimals`, `totalSupply`, `balanceOf`, `allowance`, `approve`, `transfer`, and `transferFrom` are verified.
* `next_state` retains issue, zero address balance 0, permission limits, and no zero-entry permissions. Balances and permits live in `Nat`. In [proof](Refine.lean), the stock before overflow follows from emission and non-negation. Checking the sum of all balances when calling is not necessary.
* `rollback` and `untouched` fix the error revert and the immutability of all foreign slots. A forbidden entry or log in a static context gives a separate outcome. If the argument check has worked before, the corresponding `REVERT` is saved.
* [`reject`](Complete.lean) guarantees an empty `REVERT` at any input without a single [rule ABI](../dispatch/Classification.lean) classification. Minimum length depends on the method, the tail is allowed, the addresses must be in 160 bits, all methods reject ETH.

For example, when translating, the balance remains the same. The amount should still be in the original balance. With a successful `transferFrom(a, a, n)`, the final allowance is consumed, unlimited is maintained, and `Transfer(a, a, n)` is issued. If the balance is rejected, the earlier cancellation of the permit is also rolled back.

## Why the hash condition is clearly

[Keccak.lean](Keccak.lean) computes many participants in the history, including the creator and addresses from the reads. For each participant, the balance key is checked and for each ordered pair the permission key is checked. `layoutOK` means that different logical cells in this finite set have received different physical keys. The condition is checked outside the contract. It's not in bytecode. For a big history, pairwise check is road.

Injecting all possible pairs of addresses would be a mistake. 320 bits, 256 keys. In histories where `layoutOK` is false, the theorem does not guarantee that the abstract book is correct. [Checked out.](ABI.lean) is a positive example with four addresses and a negative one with a constant hash function.

## The chain of proof

1. [VM.lean](VM.lean) reads the entire file. `run` executes instructions from PC 0 on an empty stack. Admissible transition addresses are computed with the PUSH omission and verified by the kernel. Unknown instructions and budget exhaustion give `invalid`. This outcome is ruled out by a theorem. Limits in 192 step to call and 64 to create are set in the interpreter and are not an estimate of the gas.
2. [Direct.lean](Direct.lean) proves that continuous execution is equivalent to parsing blocks. [Raw.lean](Raw.lean) reduces each body to a formula bytes of code. [Refine.lean](Refine.lean) links it to the response specification.
3. [Actions.lean](Actions.lean) proves the existence and uniqueness of the result of permitted actions. [Ledger.lean](Ledger.lean) and [Invariants.lean](Invariants.lean) link logical invoices to slots, prove the preservation of invariants, and deduce sum boundaries from calldata.
4. [Complete.lean](Complete.lean) combines statements about the frame and conducts induction by history. [Deploy.lean](Deploy.lean) associates it with the selected constructor and implementation of Keccak from Jaune.
5. [Certified.lean](Certified.lean) connects `Fixed.Strict.complete` and the execution of each frame to the constructor, the `external` table, and the `FixedToken` equations. Admissibility is calculated from the choice of method, invariant, and all equations, including the immutability of the remaining fields.

In [dependency list](../proofs.txt) for `Fixed.Certificate.complete` there are only `propext`, `Classical.choice` and `Quot.sound`. The analysis of hex during elaboration, the importation of ABI from JSON, the adequacy of the instruction model and the implementation of Keccak are all within the trust limit. The [Bridging.](ABI.lean) four-byte selectors of nine functions and six errors, as well as those of two text signature events, use `native_decide` separately.

**Boundary of results.** is the functional equivalence of specific bytes of a token’s own model with sufficient gas in the semantics of the instructions used. Full compliance of the Ethereum or Jaune interpreter, gas cost, gas exhaustion, network calculations, revert of the external call frame, and equivalence to all OpenZeppelin paths remain outside the theorem. This token has no outgoing calls. The history consists of completed token calls with their local outcomes.

## Reproduction

From the directory `experiment` with [dependency](../README.md) installed, it is enough to perform

```sh
./verify.sh
python3 -B token/anvil.py
```

The first command includes [change DSL](dsl_tests.py), [negative bytecode checks](mutation.py), and [39 comparisons to Jaune](CrossCheck.lean). For Jaune, you check the end type and the response data, and if you succeed, you have all the logs and 20 slots on four addresses. The second command is also run by `./verify.sh --full`.

Once assembled, the Lean kernel can re-check the compiled proofs of the token and language modules. [Protocol](../proofs.txt) contains the result of this verification.

```sh
export LEAN_PATH=".:$(cat .work/leanpath)" LEAN_NUM_THREADS=2
"$(lean --print-prefix)/bin/leanchecker" -v token
"$(lean --print-prefix)/bin/leanchecker" -v ProtocolCore Protocol FixedToken TokenProofs
```

[Original constructor](../dispatch/erc20.creation.hex) was taking ETH. [New version](creation.py) reproducibly adds verification of `nonpayable` from [ABI](../erc20/abi.json). The `python3 token/creation.py --write` is used for regeneration. In Anvil, when transmitting 1 wei, the original assembly unfolds, the reference and the new assembly return an empty failure. Under normal deployment, the cost went from 293 828 to 293 955 gas. Executable bytes match.

| Comparison in Anvil Cancun | [Reference OpenZeppelin 5.4.0](../erc20/Reference.sol) | FixedToken |
|---|---:|---:|
| Executable code, byte | 2 377 | 999 |
| Creation code, byte | 3 346 | 1 107 |
| Deployment, gas | 670 782 | 293 955 |
| 32 Successful Transactions, Gas | 1 017 602 | 972 151 |

The [benchmarking](anvil.py) matched the 56 main steps and the 35 additional steps, and the gas on each call of the main series matched the [deposited](../dispatch/erc20.gas.json), which depends on the selected load.
