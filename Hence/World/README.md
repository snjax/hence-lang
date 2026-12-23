# External contracts and migration

To run examples, Lean from the root `lean-toolchain` is enough.

```sh
lake build Hence.World.Examples.Oracle Hence.World.Examples.FlashWire Hence.World.Examples.Quota
```

## What dependence means

One `DSL.Interaction` entry specifies the purpose, arguments, ABI signature, method of justification, and allowed callbacks. [Wire](Wire.lean) collects calldata, and [Wire.interact](Boundary.lean) associates the response with an entry in `DSL.Frame.interact`. Static arguments and single static results or void are supported. [WireCall](WireCall.lean) attaches the selector to the canonical signature via `EVM.methodID`. `Sent` requires proof that a particular call instruction uses the desired address, call type, and memory range with these bytes, and the context of DSL is the same as the current sender and staticity. `Sent.resume` extracts the DSL response from the actual stack and return buffer. `Sent.protected` transfers the phase guarantee and postcondition to the state after the instruction for all child frame outcomes. The check of collisions of all incoming methods refers to the manager of the receiving contract.

| Recording. | What the caller can use |
|---|---|
| `.abi` | The continuation must withstand any behavior, including the absence of the expected effect on a successful response. |
| `.assumed name` | Named condition from the registry. The inference retains the explicit hypothesis `Assumptions`. |
| `.certified name` | Comparison of the actual code address with exact bytes and the theorem on the execution of these bytes. |

[Dependency](Dependency.lean) separately requires the existence of an outcome and the conformance of **everyone** outcomes. [Pure](Pure.lean) substitutes the theorem about `EVM.run` in this rule. Unsupported instructions do not give an outcome. [Oracle](Examples/Oracle.lean) checks three modes, including unsuccessful input, exclusion, REVERT, empty and incorrect response, and a separate branch for `false`. For the constant function image, the response and the remaining gas at any input are proved. This example has the same answer for all selectors.

[Execution.readOnly](Metered.lean) refers to arbitrary code in any of the three modes. At static input, the `run j f = some a` result saves all of `ledger`, including permanent and transient storage, balances, code, nonce, events, and the gas return meter. All child frames visited are static, even in discarded branches. Lots of hot addresses and slots can change. For unsupported commands, `run` can reclaim `none`, so `Total`'s commitment remains. Staticity alone does not guarantee that the calling party has handed over control in an agreed state. This requires separate phase properties and observations.

## Observations and calls

[Phase](Phase.lean) provides a single snapshot for all reads in the protected phase, including reads through different addresses. A change in callback is only allowed for an explicitly listed method, a given owner, a direct sender, and a non-static call. [Boundary.callback_origin](Boundary.lean) connects the sender to the actual purpose of the call. When revert, records are deleted and the history of already held observations is preserved.

[Flash](Examples/Flash.lean) tests the logical model of the loan on an arbitrary call finite tree. Both balances retain the amount. If successful, the lender receives the principal amount and at least a fee. Both balances were restored when rejected. Any two successful reads of different balances return the values of the same snapshot. For a valid contract, you need the `Phase.Models` theorem, which connects every observation and state after execution to that model. The user predicate filtering the observation portion cannot replace this verification in `Boundary.handoff`, where the event projection is identical.

[FlashWire](Examples/FlashWire.lean) checks the actual `onFlash` entry from `DSL.Examples.Flash`, the borrower’s address, and the encoding of the amount and fee for all 256-bit amounts. Theorem `guarded` deduces the preservation of the total balance and authorization of callbacks after the instruction with a proven compliance of the model observations. For all borrower outcomes, only ABI is required. The full bytecode of the lender and operator of the asset is not included in this theorem.

The idea of checking invariant at the control boundary is consistent with [Lithe rules for external calls](https://github.com/celestiaorg/lithe/blob/c5dc94352d20064b15698d2ca3f3f5ca5f096086/docs/src/pages/language/verification.mdx#L333). For multi-step interactions, [Lithe example with phases](https://github.com/celestiaorg/lithe/blob/c5dc94352d20064b15698d2ca3f3f5ca5f096086/docs/src/pages/language/continuations.mdx#L179) is useful. In this implementation, the fact that the frame is static does not impose restrictions on the value of the returned data.

## Quota Update

[Description](../DSL/Examples/Quota.lean) contains a single contract with versions 1 and 2. [Proof](Examples/Quota.lean) uses its open tree DSL and `Contract.admits`. Theorems `created`, `history`, and `stable_step` cover the constructor and all methods. They guarantee initialization, admin and zero in all reserved counters until upgrade. Theorems `upgrade_exact` and `migrate` cover authorization, version validation, static failure, single transition, and the admissibility of V2.

[Layout](Layout.lean) defines the law of separating whole words. In the example, the version occupies slot 0, the administrator slot 1, the fields of each address are occupied by slots `2 + 2*a` and `3 + 2*a`. Injectivity is proven on all 160-bit addresses through the inverse function. The `represents` and `switchStorage` theorems test the conceivability of all valid states and migration from any agreed storage, saving every slot except the version number. Theorems cover DSL and slots operations. The [Quota upgrade proofs](../Upgrade/README.md) separately cover proxy bytecode, routing and migration for a fixed pair of implementations. Their entry and deployment conditions must hold for the chosen instance.

## The boundary CALL, STATICCALL and DELEGATECALL

[Calls](Calls.lean) executes one instruction at the current code address and PC. The stack and memory are from `EVM.Frame`. The code is uploaded to the implementation address, and the storage and balance belong to the frame owner. DELEGATECALL retains the owner, sender, value, and static flag. Distinguished call frame, failure before entry, exclusion of the child frame, REVERT with data and normal return. Execution of unrecognized code gives `none`.

The costs correspond to [Cancun call rules](https://github.com/ethereum/execution-specs/blob/ab54779a204ea3929bdb62ea5f5e940dce11508b/src/ethereum/forks/cancun/vm/instructions/system.py#L290) and [gas-calculation](https://github.com/ethereum/execution-specs/blob/ab54779a204ea3929bdb62ea5f5e940dce11508b/src/ethereum/forks/cancun/vm/gas.py#L300). Access to the address costs 100 or 2600 gas. The non-zero-sum transfer adds 9000, while creating an account with 25000. After taking into account the expansion of memory and these costs from the balance of `b`, you can transfer up to `b − floor(b/64)` plus 2300 on payment. The initial set of heated addresses and slots, depth and balances come from the outside. Comparison [depth](https://github.com/ethereum/execution-specs/blob/ab54779a204ea3929bdb62ea5f5e940dce11508b/src/ethereum/forks/cancun/vm/interpreter.py#L60) is made with 1024 at an initial depth of 0.

[CallProof](CallProof.lean) checks the actual disassembled instructions for gas, depth and balance limitations, staticity, delegation context, and revert. When revert, the target warm-up in the parent frame, REVERT data and observation history are stored. The performer of the child frame is set separately. It requires the correct gas cost, compliance with staticity and a complete log of effects. The `pureBody` implementation uses `EVM.run` for supported clean functions and rejects precompilate addresses 1–10. The model assumes a correct input frame with 256-bit words and an acceptable stack size. It does not cover transaction preparation, CREATE, CALLCODE, or arbitrary recursive execution of child programs.

In [LocalCreate](LocalCreate.lean), a separate `Execution.LocalCreate.run` entry point supports `CREATE` in the parent frame. The constructor is executed in `EVM.Storage.run` and the child contracts are executed in `Execution.run`. Enclosed creation and external calls from the constructor are not supported yet. [Series](Series.lean) runs a sequence of normal calls through `Execution.run`. With `opening`, it starts a new transaction, takes a copy of the current storage, and clears the temporary state. Without `opening`, the call continues the current transaction. Both entry points are in the [model-testing](../../scripts/EVMClosure.lean).

[ExternalAdd](Examples/ExternalAdd.lean) connects the actual bytes of the library to DSL. The `linked` theorem is applicable to any input to a child frame with an Add image set. Theorems `all_modes` and `receipt` capture one zero-sum call node, arbitrary bytes of arguments, gas reserve, requested limit, and target warming. Checked including the wrong selector, short data, overflow and shortage of gas. Successful execution of a child frame costs 89 gas, REVERT with a sufficient budget costs 81. On top of this, costs are charged in the parental frame. The theorems `shared` and `inline_block` test that the same 5 bytes of calculation of the sum with the overflow flag operate inside another block behind 15 of the gas with an arbitrary continuation. These 15 gases only include computation and flag. Operand transfers, flag use, returns and ABI are counted separately.

[Verification of boundary cases](Examples/Calls.lean) is executed by reduction in the core of Lean.

```sh
lake build Hence.World.Examples.Calls Hence.World.Examples.ExternalAdd
```
