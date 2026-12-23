# Bytecode conformance

Each certificate makes a claim about particular runtime bytes. For Fixed, inspect `Delivery` in `Expected.lean`. For Auto, the [verifier](../scripts/verify_auto.py) reconstructs the claim from the source and artifacts. For FullFlash, inspect `delivered` in `LandedFlash.lean`. Rebuild certificates issued before these checks were introduced.

| Profile | Trailing bytes | Persistent storage | External calls |
| --- | --- | --- | --- |
| Auto | `Extension.SameReceipt` | `StorageMap` and `Footprint` | Local methods only |
| Fixed, including general arithmetic | `FixedEntry.TailIndependent` | `Timed.Framed` or `Batch.PairFramed` | `Interactions` and `Isolated` |
| Fixed with automatic publication | `FixedEntry.TailIndependent` | `WriteSet.Confined`, `WriteSet.PrefixConfined`, `Sequence.Agrees` | `Publication.Linked` and `Coherent` or `¬ Reenters` for an installed network |
| Fixed with selective lock | `FixedEntry.TailIndependent` | `WriteSet.PrefixConfined`, `Surface.StableReads` | `Window.Policy`, `Window.CheckedCalls` and `Gate.Screened` |
| Closed group | `TailIndependent` for the client | `NetworkFrame.Guarantee` and `NetworkFrame.History` for the entire group | Isolation of active owners and shared rollback |
| FullFlash, lender | `Flash.TailIndependent` | `WriteSet.Confined`, `feesFrame`, `repayFrame` | `PolicySpec` and `WindowSpec` |
| Market, including kernel-only certificates | `GatedService.TailIndependent` for the 34 named methods | Checked storage projections under the stated key conditions | [Market network histories](../Hence/Market/NetworkDelivery.lean) |
| Market slices | `GatedService.TailIndependent` for each named method in the supplied DSL | Partial method checks listed in `coverage.checkedFields` | [Service network](../Hence/Market/Universal.lean) |
| ThreePool standalone and linked | `FixedEntry.TailIndependent` for the 38 methods of the reference pool | [Pool storage](../examples/historical/ThreePool.md), plus LP and coin projections when linked | Standalone assumes the peer interfaces. [Linked verification](../Hence/ThreePool/Linked.lean) checks the peer images. |

For [local pair tables with direct entry](reentrancy.md#local-token), the default build checks `Delivery ∧ LocalDelivery`. The bytecode never reads transient storage and can write only zero to it.

Publication and guarded scalar builds with a `stableLocalReads` list check `Delivery ∧ PrefixDelivery`. The second part certifies [preservation of selected fields throughout execution](reentrancy.md#locks-and-exceptions).

For [Market](../Hence/Market/KernelTail.lean) and [ThreePool](../Hence/ThreePool/KernelTail.lean), the standalone verifier reuses a kernel proof for the approved runtime after checking the deployed bytes. The [block checker](../Hence/World/TailBlocks.lean) checks every named entry, both sides of conditional jumps and resumptions after calls. For a known selector with all static arguments present, extra bytes preserve the execution result at equal frame gas. This claim excludes transaction intrinsic gas, receive and fallback calls. The CLI reports the exact scope in `suffixIndependence`.

Method counts refer to the bundled contracts. For example, the [second swap test](../scripts/test_three_pool_exchanges.py) adds `exchange_strict` and checks a linked ThreePool build with 39 methods.

## From creation to the last receipt

Every direct Auto delivery includes a [history theorem](../Hence/IR/Auto/Lifecycle.lean). Choose any creator, a vacant target outside the precompiles, a ledger and an access list. Send zero value and canonical constructor arguments. For all sufficiently large creation budgets the initcode installs the certified bytes in an initialized state. A [constructor with arguments](../Hence/IR/Auto/Lifecycle/Factory.lean) may instead revert with empty data when the source allows that rejection. Use `--cover` to check successful examples. The scalar and account profiles also support explicit bounds with `--gas`.

After installation, choose any finite sequence of entered frames whose storage owner and code address are the target. Callers, calldata, values, static flags and budgets may vary. An invocation can open a fresh transaction. The verifier derives the starting state from deployment and proves that the whole sequence has receipts. Each receipt must match the source transition, calldata and storage guarantees together. A failed frame leaves the logical state unchanged. For example, a failing withdrawal between two reads cannot change the balance observed by the second read.

The theorem begins at the creation envelope and uses the entered frame model. Address derivation, transaction inclusion, sender nonces and balance transfers by a parent frame lie outside this claim. Linked calls and proxies use their own delivery rules.

### Indexed storage

The indexed [plain](../Hence/IR/Auto/Relation/Lifecycle.lean) and [constructor](../Hence/IR/Auto/Relation/Lifecycle/Factory.lean) proofs carry the map from addresses to storage slots through the entire series. A spender gets a permanent ID on the first positive grant. If all 2^95 − 2 IDs have been assigned, a positive grant to a new spender can revert. Clearing an allowance keeps the ID. Reading a pair, spending an allowance or setting it to zero requires no allocation.

Run [the indexed token](../scripts/hence.md#indexed-auto-bytecode) with `--qualify` to check both parts. The `--cover` check finds a successful example of each method. The `--gas` check proves a creation budget and per-method frame bounds. For valid storage, a decoded request with sufficient gas has a unique source outcome. The [indexed theorem](../Hence/IR/Auto/Relation/Funding.lean) requires the corresponding receipt and state or an allocation failure with a successful source witness, an exhausted registry and a complete rollback. More gas cannot supply a missing ID.

For [Token](cli.md#check-an-indexed-token), a [separate theorem](../Hence/IR/Auto/Relation/Property.lean) lifts a scalar property such as constant supply from the model to the indexed deployment, including failed calls. The [account book proof](fixed.md#checking-the-deployed-token) uses different storage assumptions.

### Linked ThreePool calls

For the reference pool, the [journal gas tables](../scripts/hence.md#threepool-histories) cover 27 local methods at every frame gas budget and 11 methods that call other contracts. After any covered direct prefix, the [read](../Hence/ThreePool/ReadSuccess.lean) and [transfer](../Hence/ThreePool/MoveBudgets.lean) rules derive the outcome from the DSL, request and state of the installed peers. Callers need no separate prediction. Coin reads require the pool in the checked participant book. Transfers require the pool and sender. LP supply reads need no extra key.

For the 11 methods, allow at least `frame` gas for a return. For a denial, use `denialFrame` in the gas report or `frame + gas.denialExtra` in the journal table. The five read schedules reserve five extra gas for denial. The six transfer schedules already include it. With that budget the proof fixes the response bytes and, on success, every persistent slot of the pool. If a child refuses, the pool reverts with empty data. Even a refusal by the last LP burn undoes all earlier transfers before fees. The [history proof](../Hence/IR/Auto/Batch/JournalClosed.lean) also covers admitted calls that run out of gas.

## Trailing calldata

Suppose `data` already contains a selector and all argument words for a static ABI, at least `4 + 32 * n` bytes. Under the profile's preconditions, with identical state, environment and gas on entry, any byte string `suffix` satisfies

```lean
run j f = run j {f with data := f.data ++ suffix}
```

Equality covers return data or failure, the state journal, nested observations and remaining gas. It excludes intrinsic transaction costs. Extending a short request can make it valid. The theorem does not cover dynamic ABI arguments or arbitrary fallback functions.

* [Fixed](../Hence/IR/FixedTail.lean) requires installed code, a known selector and sufficient length. It covers failures from invalid argument values, nonzero `msg.value` and blocked entry.
* [Auto](../Hence/IR/Auto/Extension.lean) assumes `WorldReady` and `StaticABI.Decodes` and also checks equality of the decoded arguments.
* [FullFlash](../Hence/Flash/Tail.lean) requires installed code and a decoded request to the lender. Phase authorization is checked separately.
* [Market](../Hence/Market/StaticTail.lean) and [linked ThreePool](../Hence/ThreePool/StaticTail.lean) require installed code, a matching selector and the full argument region. Dirty argument words, unexpected call value, a held lock and insufficient frame gas are included. Appending to the empty input of `receive()` can change the selected entry. The proof excludes this case.

The [body checker](../Hence/EVM/TailCheck.lean) tracks stack constants, follows conditional jumps and checks the bounds of every `CALLDATALOAD`. It rejects unknown read offsets and reads extending even one byte past the argument region. The entry length check has a separate proof.

For the historical pools a [graph check](../Hence/World/TailGraph.lean) records the program counter and abstract stack together. This matters when two paths share code but return to different locations. The checker requires the initial state and every possible successor, including loop back edges. An incomplete graph fails verification. Search limits do not bound runtime iterations. A use of `CALLDATASIZE` inside a body needs a separate rule, for example a [branch on nonempty input](../Hence/World/TailNonempty.lean) whose outcome is fixed by the selector.

For [Market slices](../Hence/IR/Auto/ServiceTail.lean), the verifier derives the argument length from the parsed endpoint and checks the actual jump target in the certified dispatcher. Renaming a function changes its selector. Reordering the table or changing the price formula for `receive()` can also change the paths checked in the runtime. Verification repeats on the resulting image.

An [Auto migration proxy](../Hence/IR/Auto/BoundedABI.lean) checks a single request-length table against both approved sources. For a complete method request it preserves the proxy frame outcome for every suffix at the same entry gas, before and after migration. This includes the methods added to the second version once it is active. A short request stays short. The [upgrade guide](../scripts/hence.md#initializing-the-proxy-from-the-first-contract) describes the supported ABI and gas overhead. This also covers the [reader and funded profiles](../Hence/IR/Auto/MigrationReader.lean). Their quoted frame budgets already cover the lookup, even if the complete ABI request has a long suffix. For [indexed migrations](../scripts/hence.md#migrating-indexed-user-rights), the proxy guarantee covers each version supplied with its implementation package. Supplying both also proves the history across the switch.

For a [Fixed upgrade](../scripts/fixed_upgrade.py), each implementation must satisfy the suffix rule for its own ABI. This includes methods introduced by the upgrade. The guarantee starts at entry to the implementation. A [proxy that copies the entire input](../Hence/Upgrade/Proxy/Prepare.lean) may spend more gas on a longer request and leave less for the implementation. With a fixed transaction budget that can change success to failure.

## Unique results

Each Auto delivery requires [Contract.Determined](../Hence/DSL/Determinism.lean) for the selected constructor and every declared method. Fix the entry context and replies. The method determines a plan, including the result and trace. Any two final states realizing that plan must agree on **every** logical key. Failure restores the initial state. The property also covers aliases and fields omitted from physical storage.

Uniqueness alone holds vacuously if no state satisfies the equations. The separate execution proof supplies the witness under its deployment and runtime premises. A failed equation or invariant gives no permission to insert a revert.

The [verifier](../scripts/verify_auto.py) requires uniqueness for direct Auto deliveries, including parameterized constructors and gas certificates. It applies the same check to both versions of an upgrade, to the peer in a certified view and to any Auto package linked to an order or ratio proof. A standalone proof about the source model remains independent of deployment. It can hold for every allowed transition even when the equations have several solutions.

The [autoprover](../scripts/auto_unique.py) can use an equality, conservation of a field total or a tight integer band. For an explicit method it checks all writes together, without enumerating the guard combinations. Run `python3 -B scripts/test_auto_unique.py --linked` to exercise a weakened invariant and a missing theorem against unchanged bytecode. Rebuild Auto packages created before this requirement.

## Reading an Auto conformance record

Run [`build` and `verify` with `--qualify`](../scripts/hence.md#a-successful-path-to-each-auto-method) to require the complete set of checks for local Auto contracts. The CLI prints a `Conformance` JSON line after replay. It also prints this line for individual `--gas`, `--cover` or `--paths` checks. Treat this as a summary for review. The verifier never accepts it as a proof.

| Status | Meaning |
| --- | --- |
| `proved` | Checked within the recorded scope. A successful path establishes existence for one input per method. |
| `conditional` | The proof has additional premises such as a minimum frame budget. The receipt can be a specified revert. |
| `open` | This run lacks the named check. Run again with the indicated flag. |

Compare the source, decoded creation and runtime image hashes, the ABI, layout and manifest hashes, then inspect the inventories and trust reports. Each inventory identifies the statement and ABI roots and hashes their reviewed module lists and Lean source files. The toolchain is recorded separately. The entry witness digest binds the exact sequence for every method. Two different witnesses can both be valid.

A package built with gas bounds replays them on every verification. Qualifying a plain package adds an independent proof under `inventories.supplementaryGas` for this run and leaves all files unchanged. Both cases require a fresh path check to claim reachability.

The [lifecycle theorem](../Hence/IR/Auto/Lifecycle.lean) connects creation and a finite history of direct calls. The [funded outcome](../Hence/IR/Auto/Fulfillment.lean) identifies the unique specified response and resulting logical state for decoded requests with enough frame gas. The bound excludes transaction inclusion, parent execution and refunds. An invalid constructor input can fail within its gas bound. A history starts only after successful installation.

## Entry reachability

A source can require every call to revert. The [Auto coverage check](../scripts/hence.md#a-successful-path-to-each-auto-method) adds a separate existence requirement to the ordinary delivery proof. The verifier pins the source, ABI, creation and runtime bytes and every proposed call in [the statement](../scripts/auto_cover.py). It independently checks the statement dependencies, proof and trust report. No search result can discharge an execution obligation.

[Reach.Covers](../Hence/IR/Auto/Reach.lean) requires a nonempty method list and exactly one successful path ending at each index in source order. Every path begins with the same successful constructor arguments, creator and installed image. Each call uses its declared selector, checked ABI words and zero value. Only persistent storage carries over to the next entered frame. Every step must return success, including intermediate calls. Reverts, exceptions, unsupported execution and stale code fail the check.

The witness uses the Cancun deployment and local storage machines, address 131072, 15 million creation gas and one million gas per entered frame. Senders are non-precompile addresses distinct from the contract. These model inputs omit transaction inclusion, sender balances, signatures and address derivation. This proves one successful example per entry for the selected configuration. It does not establish success for every constructor input, caller or branch. The main delivery theorem continues to quantify over its full input domain.

## Storage preservation

The verifier compares persistent storage at entry and completion. Reverts restore the input journal. A final-state check alone allows temporary writes followed by restoration, so visibility during external calls needs a separate proof.

In [Auto](../Hence/IR/Auto/Footprint.lean), the verifier extracts update targets from the executed DSL branch. Every other logical key keeps its value. A physical word may change only if the layout proof links it to a target. For two fields packed at bit `b`, the verifier separately checks preservation of `word % 2^b` and `word / 2^b` for any field outside the update. The layout proof covers the split and upper-field offset.

In [Fixed](../Hence/IR/Auto/Batch/StorageFrame.lean), the response and all changed words must match one allowed DSL transition, including for address tables. Unspecified slots keep their original values even when nonzero. `Preserved.read` implies preservation of any mask or field projection of an unchanged word. For [pair keys](../Hence/IR/Auto/Batch/PairStorageFrame.lean), `Ready` and `Covers` apply to the pairs under consideration. Histories over logical pairs require key separation. Direct entry also requires a free lock.

[WriteSet](../Hence/World/WriteSet.lean) can confine writes to a finite list of slots even across calls to unknown code. It tracks `SSTORE` addresses and rejects `DELEGATECALL` in the protected program. A frame accessing the owner's storage must execute its own code. This is assumed at the root and proved for descendants. In FullFlash only the fee slot can change. The actual fee and settlement calculation need separate protocol proofs.

## Reentrancy

The [publication profile](reentrancy.md) proves that exposed reads agree on one snapshot, or that a closed call graph prevents reentry to the owner. Look for `profile = publication` in `assumptions.json`.

For Fixed, run `hence explain examples/fixed/OracleCache.lean --engine fixed` to inspect the compiler's choice for methods with external calls.

| Method | Protection |
| --- | --- |
| Local | A zero write to transient storage can detect a static context. |
| View with an external call | Reads use the initial state. The entire external subtree executes in static mode. |
| Update with an external call | Proven publication needs no lock. Otherwise the method acquires the lock before yielding control. Only verified independent reads in `openWhileLocked` can reenter. Success releases the lock and failure rolls it back. |

This implements a conservative form of [checks-effects-interactions](https://docs.soliditylang.org/en/latest/security-considerations.html#use-the-checks-effects-interactions-pattern). When an update depends on a callee's response, validation and commitment happen under lock. The compiler supports limited reordering. The [bytecode checker](../Hence/IR/Interaction.lean) checks entry, acquisition and release paths. Only the dispatcher may read the transient lock in an ordinary method. The [isolation property](../Hence/IR/Auto/Batch/Isolation.lean) covers the same execution's observation tree, including reverted subtrees.

[Flash loans](flash-policy.md) explicitly declare a phase and a single permitted handler in a separate profile. Entry protection cannot hide an address's ETH balance or the state of other contracts. Atomicity across arbitrary dependencies requires a separate proof.

In the semantics, `none` means unsupported execution. Two equal `none` values say nothing about successful execution. Claims about a specific outcome require `run … = some o`. Complete histories involving external code depend on the coverage conditions of the profile.

### Cancun memory copies

The [World runtime](../Hence/World/Execution.lean) supports [MCOPY](https://eips.ethereum.org/EIPS/eip-5656)
in ordinary and static frames. It reads the source before writing, so either range
can overlap the other. The charge is `3 + 3 × ceil(size / 32)` plus memory expansion
through the end of **both** ranges. A zero-length copy costs 3 gas even at maximal
offsets. See the [Cancun reference implementation](https://github.com/ethereum/execution-specs/blob/master/src/ethereum/forks/cancun/vm/instructions/memory.py#L134-L166).

The [exception checker](../Hence/IR/Auto/FrameAbort.lean) computes the threshold
before allocation. A missing operand or insufficient gas halts the frame with
zero gas. MCOPY does not access calldata, storage or another contract. The smaller
standalone `EVM.run` and `EVM.Storage.run` profiles still exclude this instruction.

## Regression tests

```sh
lake build Hence
lake env lean --trust=0 tests/TailCheck.lean
lake env lean --trust=0 tests/WriteSet.lean
lake env lean --trust=0 tests/FixedStorageFrame.lean
lake env lean --trust=0 tests/Interaction.lean
python3 -B scripts/test_mcopy.py
python3 -B scripts/test_auto_extension.py
python3 -B scripts/test_fixed_conformance.py
python3 -B scripts/test_flash_source.py
```

After installing the [pinned bench tools](../bench/toolchain.py), run
`python3 -B scripts/test_mcopy.py --anvil` to compare memory and gas boundaries
with Anvil. The test deploys the legacy and via-IR solc builds of
[FixedToken](../bench/FixedToken.sol) and compares ten read calls with Lean.
Both `name()` and `symbol()` reach MCOPY. Passing the static coverage scan
proves that each token frame has a modeled outcome. The ten sample calls
check concrete return values and gas costs.
