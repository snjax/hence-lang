# Reentrancy and state visibility

Reentrancy occurs when a nested call enters an active storage owner again. It becomes dangerous when the nested call observes a partial update, exceeds its permissions or loses its effects when the parent resumes. Ruling out reentry and proving that a callback is safe require different guarantees.

Fixed selects protection automatically. When the compiler proves that it can publish the new local state before the external call, a callback may observe that state before the callee confirms the operation. If your integration needs every nested entry to fail, pass `--guarded` at build and verification time. For trusted local Lean files use `--engine fixed`. The alias `--engine cei` remains for compatibility. The [CLI reference](../scripts/hence.md#publishing-state-before-an-external-call) covers profile selection, older packages and specialized certificates.

| What the verifier establishes | Visibility during a call | Example |
| --- | --- | --- |
| No external calls | No opportunity for a callback | [Count](../examples/fixed/Count.lean) |
| All local updates complete before a single confirmation | All methods see a consistent new state | [PublishPair](../examples/fixed/PublishPair.lean) |
| Installed code rules out a return path | No reentry to the owner during a series of calls | [PublishBatch](../examples/fixed/PublishBatch.lean) with a manifest |
| Lock required, some getters independent | Only verified stable local reads | [OracleCache](../examples/fixed/OracleCache.lean), [SelectivePay](../examples/fixed/SelectivePay.lean) |
| Lock required, no proved exceptions | All entries blocked, including views | [BatchPay](../examples/fixed/BatchPay.lean) |
| Explicit callback phase | Only the named handler, subject to phase and sender checks | [FullFlash](flash-policy.md) |

## Definition over EVM executions

A frame starts with journal `j` and environment `f`. Let `owner(f)` be the address whose persistent and transient storage the frame uses, and `codeAt(f)` the code address. These can differ. [Reentry.lean](../Hence/World/Reentry.lean) defines reentry in the Cancun model as follows.

```text
Reenters(j,f,k,g) ≡
  ∃ p t, Reached(start(j,f), p)
       ∧ step(p) = enter(t)
       ∧ Descendant(t.entry, t.child, k, g)
       ∧ owner(g) = owner(f)
```

`Reached` includes prefixes in which some children have already returned. `Descendant` includes the subtree root. The required `enter` step makes `g` a strict descendant of `f`. For one history, consider a single stack branch and its prefixes. For a property of code, quantify over all such executions. Two successive calls within a transaction do not qualify once the first has returned. Self-calls, indirect callbacks and `STATICCALL` count. The definition treats `DELEGATECALL` conservatively because it already uses the same storage owner. An entry that immediately reverts counts as an attempt. A later revert by an ancestor cannot erase an observation.

For a [closed group](network.md), the verifier checks every active owner and bounds storage changes across the group at every prefix. In an open network, blocking entry to a pool still leaves balances visible through the token contract.

## What should the observer see?

Let `I(s)` be the invariant, `R(s,J)` relate state to journal, `V` be the available views and `T(s,u,b)` allow a transition from `s` to `b` on request `u`. At the point of publication, **one state** `b` must explain every successful read.

```text
∃ b, T(s,u,b) ∧ I(b) ∧ R(b,Jcut)
   ∧ ∀ v ∈ V, ∀ x, successfulRead(Jcut,v,x) ⇒ result(v,x) = v(b,x)
```

The transition commits only on confirmation. Failure restores the entry state, rolling back child effects too. Observations must be consistent even during an attempt. For a change from `(2,3)` to `(5,7)`, a callback must never see `(2,7)`. Choosing a snapshot independently per field would miss the bug. Two reads separated by a nested update can legitimately see different snapshots.

The parent must also preserve the child's journal `Jchild` on success. Writing a cached balance over `Jchild` could erase a nested update even if every read was consistent. In [Publication.lean](../Hence/IR/Auto/Remote/Publication.lean), `Published` links the state at `CALL` to the DSL result and exact request. `Coherent` derives a common snapshot using the invariant, word bounds and field projection. `Surface.Views` links each view to that snapshot. `interaction` and `respond` specify the continuation for any gas budget, including depth failure, child failure and out-of-gas during response validation. On success the parent returns the child's resulting journal.

Publication establishes a local linearization point. It leaves global ordering, [effective callback freedom](https://u.cs.biu.ac.il/~zoharyo1/popl18.pdf) and price safety open. To relate pool reserves, LP supply and token balances, prove a joint invariant tied to all participating code. [Balancer's reentrancy analysis](https://forum.balancer.fi/t/reentrancy-vulnerability-scope-expanded/4345) illustrates a price derived from the pool and Vault at different stages of one operation.

## How the compiler selects the code

The [generator](../backend/fixed_cei.py) proposes an implementation. The [checker](../scripts/publication.py) fixes the source, creation code, runtime and dependencies in `Expected.lean`. Lean checks `Request.delivered` for that implementation. It covers ABI dispatch, trailing calldata, invariants, representation, physical write boundaries and execution. A separate scan checks that the entire publication runtime is free of `TLOAD` and `TSTORE`, skipping `PUSHn` operands.

### Local token

Fixed automatically selects direct entry for contracts with address-pair tables when all updates support it and there are no external calls. All six [Token](../examples/fixed/Token.lean) methods qualify. `totalSupply()` never reads a lock. The state-changing methods contain two zero-valued `TSTORE` instructions. A static call fails before processing a transfer, even when its value is zero.

The verifier checks `Delivery ∧ LocalDelivery`. The `localOnly` predicate excludes transfers of control. The scan excludes `TLOAD`, and `Direct.clearOnly` allows only zero writes to transient storage. With no callees, `Direct.graph` implies `¬ Reenters` for any frame entering this code. The allowance table still requires `LP.Separate` for distinct keys and `PairHistory.Covers` for coverage of all calls in the history.

### One open call

In [Settlement](../examples/fixed/Settlement.lean), a successful call must satisfy two requirements.

```lean
external record(n : uint256) => do
  requireTrue s.service Clearing.settle(msg.sender, n)
  update s { last = n }
```

With publication, the write to `last` occurs before `CALL`. Confirmation requires exactly one 32-byte word containing 1. Empty data, another value, the wrong length or call failure causes rollback. The callee may invoke any method, including the same selector. A `true` response alone cannot prove that payment took place.

Call count alone is insufficient. The generator supports local scalar reads, independent writes from `uint256` arguments or the sender, and calls with strict confirmation and zero ETH value. It declines to reorder when the target changes, the response determines a write, or the method needs additional external reads, indexed state or other unsupported effects. It considers all entry points together to prevent bypass through another method. If no candidate applies, it uses ordinary Fixed when supported. Failure to verify a proposed candidate stops the build.

### Multiple calls

In [PublishBatch](../examples/fixed/PublishBatch.lean), the invariant fixes `service = 1024`. In the [manifest](../examples/fixed/PublishBatch.peers.json), `targets` maps slots to addresses and `code` maps decimal addresses to full runtimes. Replacing an address load with a literal must still satisfy the DSL transition. The calls `record(a)` and `record(b)` keep their order. Ruling out reentry does not establish that they commute. If the second fails, the entire parent operation rolls back.

[CodeDirect](../Hence/World/CodeDirect.lean) checks a finite set of code images. Every call target must resolve from a literal and belong to the set. The analysis discards stack knowledge at control transfers. An unknown address, arbitrary nested target, missing callee or delegation from the root prevents certification. `Direct.graph` alone permits internal cycles and delegation. A package with a manifest also requires a [network proof](network.md). `NetworkFrame.Guarantee` covers client entry and direct entry to each peer. The verifier excludes cycles and delegation throughout the group and checks each participant's write set. Suspended ancestors retain their storage until return. Outside observers cannot gain control during the operation. Parent failure rolls back even successful nested writes.

`Direct.graph.sound` gives `¬ Reenters` for every descendant when all listed images are installed and the client owner is outside the manifest. `Direct.intact` protects a suspended account. `Boundary.next` checks each earlier call and its continuation against the actual journal. The publication rule checks the last call. [WriteSet.Confined](../Hence/World/WriteSet.lean) bounds persistent writes to the owner throughout the tree. For a computed `JUMP`, the checker considers every valid `JUMPDEST` with unknown stack contents.

The manifest is a **deployment assumption**. The runtime skips code comparisons. Check the installed code, owner, network revision and stability of these bindings before relying on a certificate. Replacing a dependency requires rechecking. Pinning only a proxy with dynamic `DELEGATECALL` is insufficient. An explicit `--closed-peers` requires a certificate and prevents silent fallback to another profile.

The [bundle checker](../Hence/Proof/Bundle/README.md) can also prove that a proxy always calls one of several installed implementations, including a choice controlled by a storage flag. Its `Executes` certificate guarantees a defined outcome for each invocation, including reverts. It allows recursive calls and delegation. Use a separate isolation or callback proof before removing a lock.

### Locks and exceptions

With a full lock, [Gate](../Hence/World/Gate.lean) checks transient slot 0 before dispatch. [GateTree](../Hence/World/GateTree.lean) propagates rejection through the call tree. Response checks and dependent updates occur under the lock. `STATICCALL` prevents writes but still permits inconsistent reads. A `TLOAD` check enforces the lock for static calls too. [EIP-1153](https://eips.ethereum.org/EIPS/eip-1153) specifies ownership, rollback and clearing of transient storage.

A getter exposed during a locked phase must give the same observable result across all allowed intermediate states for that operation. A constant qualifies, as does a local getter whose read set remains unchanged and independent of mutable fields. For packed fields, consider overlap between bit masks.

The compiler identifies stable local reads separately. Publication and simple guarded scalar builds check `Delivery` together with `PrefixDelivery`. Compare `writableSlots` and `stableLocalReads` in `assumptions.json` with the statement in `Expected.lean`. The verifier reconstructs both lists. More complex Fixed profiles may omit this additional certificate.

Let `W` be a verified superset of writable slots and `J₀` the entry journal. With the runtime installed and the correct root code address, [`PrefixConfined`](../Hence/World/WriteSet.lean) establishes the following for every reachable prefix `p`.

```text
∀ k ∉ W, storage(p, owner, k) = storage(J₀, owner, k)
```

Even a write that a later `REVERT` undoes can prevent a proof of independence. [`StableReads`](../Hence/IR/Auto/Remote/Publication.lean) carries the selected field representations from `J₀` to every prefix. Lean checks that each entire field range is disjoint from `W`, along with slot projections, names and equality of the corresponding DSL methods. Method availability needs a separate check.

Publication leaves all local reads unlocked. In mixed scalar contracts, the compiler can check the lock after dispatch on protected branches only. For example, [OracleCache](../examples/fixed/OracleCache.lean) acquires the lock in `sync()` before querying the token and stores the response in slot 1. A callback can read slot 0 through `asset()` without `TLOAD`. The same callback cannot enter `stored()`, `live()` or `sync()`. [SelectivePay](../examples/fixed/SelectivePay.lean) applies the same policy across two consecutive calls.

[Window.Policy](../Hence/IR/Auto/Remote/Window.lean) checks the final bytecode with the lock held for arbitrary calldata and gas. Only rejection or an ABI-correct read of the permitted getter's exact slot is allowed. The check covers dispatch, unknown selectors, length, value and gas exhaustion. Successful reads preserve contract state, emit no events and make no calls. The EVM model accounts for slot warming.

For `profile = selective`, `openWhileLocked` lists the exposed getters. `Remote.Window.CheckedCalls` links the root call to execution with supported children. It covers all observations of the state-changing method, including indirect calls and reverted branches. The [tree checker](../Hence/World/Window.lean) uses the journal at each reentry point. This profile certifies an individual call. Use `--guarded` for the full-lock history certificate.

Selective access supports direct scalar getters alongside methods that store an external response or send a sequence of payments. Arrays, separate local updates and complex effects do not receive this optimization. If Lean rejects the proposed bytecode, the build stops. Editing the JSON list cannot grant access.

[FullFlash](flash-policy.md) links `during flash` to `callback flash.repay`. Only the direct borrower can enter that handler during `onFlash`. Repayment closes the window before calling the token. A second loan and `feesPaid` remain blocked. The lender checks repayment against its balance. [ERC-3156](https://eips.ethereum.org/EIPS/eip-3156) uses a different ABI and confirmation sequence.

## Reproduction

From the repository root, with the pinned version of Lean installed, run the following commands.

```sh
export PATH="$PWD/bin:$PATH"
hence explain examples/fixed/Settlement.lean --engine fixed
hence build examples/fixed/Token.lean .work/local-token --trust native --engine fixed
hence verify examples/fixed/Token.lean .work/local-token --trust native --engine fixed
hence build examples/fixed/OracleCache.lean .work/selective-cache --trust native --engine fixed
hence build examples/fixed/Settlement.lean .work/pub --engine fixed --trust native
hence verify examples/fixed/Settlement.lean .work/pub --trust native --engine fixed
hence build examples/fixed/PublishBatch.lean .work/batch --trust native --closed-peers examples/fixed/PublishBatch.peers.json --engine fixed
hence verify examples/fixed/PublishBatch.lean .work/batch --trust native --closed-peers examples/fixed/PublishBatch.peers.json --engine fixed
python3 -B bench/toolchain.py --only solc --only anvil
python3 -B scripts/test_publication.py --anvil
```

The installer downloads the pinned Linux x86-64 versions of solc and Anvil. The test verifies both SHA-256 digests before building. Omit `--anvil` to run only builds, verification and negative tests. Use an empty output directory for each `build`. Inspect `assumptions.json`, `Expected.lean`, `Request.lean` and `trust.json`. The `native` mode trusts native Lean computation. The [EVM model limits](trust.md) still apply. `Linked` assumes a valid initial representation, installed code, the owner's own code address and zero in the owner's transient slot 0 on entry. Unsupported execution can return `none`, which gives no evidence of safe rejection. Publication covers a local transition and its continuation. Fully guarded Fixed has a separate `Timed.TotalWithPeers` theorem for histories.

Two regression fixtures set their peer to their own predicted deployment address. The test checks the deployed runtime and the nested call trace on Anvil.

- [SelfPublish](../tests/SelfPublish.lean) calls its own getter after publishing a word. Only a reply of 1 commits. The trace must show the pending value even when 0 or 2 causes rollback.
- [SelfCache](../tests/SelfCache.lean) uses nested `STATICCALL`s under a lock. One transaction reads the immutable source, catches a blocked read of the mutable cache and reads the source again. The last call checks that the lock was released before the transaction ended.

The [Cancun test](../scripts/test_publication_anvil.py) compares two builds of Settlement with the same callee returning `true`. The table shows byte lengths and `gasUsed` for individual transactions.

| Build | Creation bytes | Runtime bytes | Deployment | First record(8) | settled() |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fixed with `--guarded` | 157 | 112 | 100429 | 48527 | 23345 |
| Fixed with publication (default for Settlement) | 148 | 103 | 98473 | 48206 | 23230 |

For `OracleCache`, the same `asset()` request is measured in a separate transaction. Checks on other branches increase runtime by 6 bytes. In this scenario, the savings cover the cost of deploying after 11 reads. The frequency of calls to other methods also affects the outcome.

| OracleCache protection | Creation bytes | Runtime bytes | Deployment | asset() |
| --- | ---: | ---: | ---: | ---: |
| Full lock | 278 | 233 | 126549 | 23381 |
| Selective | 284 | 239 | 127845 | 23253 |

The gas benchmark excludes callbacks. A separate observer tests both `PublishPair` fields, makes a nested update, then confirms or rejects the operation. Another test checks call order and failure at either of two calls to the same callee.

In the [Anvil test](../scripts/test_publication_anvil.py), the same observer reenters both versions of `Settlement`. The lock rejects both reads and writes. With publication the observer reads 8 and writes 9. The value remains 9 after return. For `PublishPair`, the test covers all four ordered combinations of `publish` and `reverse` and both getters in each mode. The recorded `PublishPair` images use 272 runtime bytes with publication and 271 with `--guarded`. With the same target returning `true`, deployment costs 135017 versus 134813 gas. The first `publish(17,19)` drops from 70795 to 70461 gas, saving more than the extra 204 gas at deployment.

For `Token`, `STATICCALL` to `totalSupply()` returns the initial supply. A zero-value self-transfer with identical sender and arguments succeeds via `CALL` and fails via `STATICCALL`.

## How Certora checks reentrancy

Three mechanisms matter for this comparison with Certora Prover at revision `86fda496a86b2a1fcf48daaf8bfb828d162d0eee`.

1. The [built-in viewReentrancy rule](https://docs.certora.com/en/latest/docs/cvl/builtin.html) checks observations. The [CVL generator](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/lib/Shared/src/main/kotlin/spec/genericrulegenerators/ViewReentrancyGenerator.kt#L27-L53) starts with a state-changing method of the current contract. [ViewReentrancyChecker](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/src/main/kotlin/rules/genericrulecheckers/ViewReentrancyChecker.kt#L39-L106) selects public views and unresolved call sites. [CallAttributes](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/src/main/kotlin/vc/data/taccmdutils/CallAttributes.kt#L35-L53) treats unknown signatures and symbolic or unknown targets as unresolved. A known signature alone cannot exclude callbacks. [Instrumentation](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/src/main/kotlin/rules/genericrulecheckers/ViewReentrancyInstrumenting.kt#L541-L608) compares the entire vector of observations with the initial or final snapshot. The exhaustive option splits the condition into pairs. This revision assumes success for [inserted reads](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/src/main/kotlin/rules/genericrulecheckers/ViewReentrancyInstrumenting.kt#L717-L761) and constrains the [unresolved call](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/src/main/kotlin/rules/genericrulecheckers/ViewReentrancyInstrumenting.kt#L766-L778) to return success. By [default](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/lib/Shared/src/main/kotlin/config/Config.kt#L3819-L3835) the inserted reads follow the call. `vr_checkBeforeUnresolved` moves the [observation point](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/src/main/kotlin/rules/genericrulecheckers/ViewReentrancyInstrumenting.kt#L143-L156) ahead of it. Mandatory rejection under lock needs a separate check. Hence uses a common witness in `Coherent` for exposed views and checks the outcome in `GateTree` for blocked entry.
2. [StrongInvariantInliner](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/src/main/kotlin/instrumentation/transformers/StrongInvariantInliner.kt#L49-L60) checks a strong invariant before an abstracted call and assumes it on continuation after an ordinary call. Delegation has a separate case because it can change caller storage. Hence also checks the state immediately before yielding control. The publication proof makes no assumption that the callee restores the caller's storage.
3. [Havocer](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/src/main/kotlin/analysis/icfg/Havocer.kt#L386-L428) selects the contract state that can change arbitrarily. `HAVOC_ECF` excludes the caller. `HAVOC_ALL` permits changes to the caller too. The default depends on configuration and call type. Excluding storage from this set cannot establish that no return path exists. In a closed network, Hence derives preservation of suspended accounts from the callees' code.

For reproducibility, record the configuration. The [defaults at this revision](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/lib/Shared/src/main/kotlin/config/Config.kt#L1525-L1545) include `havocAllByDefault = false` and `havocUnresolvedCalleeBalance = false`. For an ordinary unknown `CALL` without a summary, the caller's state is protected by assumption. The [balance model](https://github.com/Certora/CertoraProver/blob/86fda496a86b2a1fcf48daaf8bfb828d162d0eee/src/main/kotlin/analysis/icfg/Havocer.kt#L166-L175) describes an additional optimistic assumption about the callee's ETH balance. Record explicit [call summaries](https://docs.certora.com/en/latest/docs/cvl/methods.html) and [strong invariants](https://docs.certora.com/en/latest/docs/cvl/invariants.html) too. A comparison with an open callee under CEI must allow callbacks to change the caller through permitted nested operations.

### Techniques from the Certora examples

In [Reentrancy.spec](https://github.com/Certora/Examples/blob/6348aa1c33585bf08bdb3b49bdb781f165335095/CVLByExample/Reentrancy/certora/spec/Reentrancy.spec#L4-L37), the rule selects two state-changing methods `f, g`. A hook intercepts `CALL` from the first, tries to invoke the second and checks for failure. This example explicitly handles two methods. Other selectors report failure without an attempted call. Extending the ABI requires updating that list. A full lock in Hence rejects entry before selector decoding. Selective protection checks every dispatch branch and every permitted read path.

In [NoGuardSafety.spec](https://github.com/Certora/Examples/blob/6348aa1c33585bf08bdb3b49bdb781f165335095/CVLByExample/Reentrancy/certora/spec/NoGuardSafety.spec#L6-L40), flags track storage reads and writes on either side of the first `CALL`. This can quickly identify risky continuations. For `CALL₁ → SSTORE → CALL₂`, there is no access before the first call. A single flag cannot establish that the second callee observes a consistent snapshot. Hence checks every edge in the sequence, state preservation and continuation order. The CVL examples informed the tests. Building Hence does not run Certora Prover.

[Lithe](https://github.com/celestiaorg/lithe/blob/c8c56a4c680610d6309eb1600bac29ef39867ae5/docs/src/pages/language/reentrancy.mdx) holds the lock through deferred calls and continuations while leaving `view` and `pure` open. A local view of a fully published snapshot can safely use that optimization. If a price depends on another storage owner, the checked relation must also include that owner's state.
