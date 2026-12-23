# Reentrancy

A nested call can enter a contract that is still handling its first request. A read can be enough to cause harm. If a pool changes its reserves from (2, 3) to (5, 7), a callback that sees (2, 7) could use a price the pool never intended to offer.

## Publish a complete update

The [PublishPair contract](../examples/fixed/PublishPair.lean) records two values and requires confirmation from an observer.

```lean
external publish(a : uint256, b : uint256) => do
  requireTrue s.observer Observer.accept(a, b)
  update s { x = a, y = b }
```

These are conditions on a successful transition. When Fixed proves it can publish this change before the call, the observer can read the complete new pair. A failed confirmation rolls back the parent and child effects. If the observer completes another allowed update, the parent must preserve that update when it resumes.

## When does the compiler lock?

| Case | What a nested caller can do |
|---|---|
| Local [token](../examples/fixed/Token.lean) | No external call can start a callback. |
| A complete local update before one confirmation | A callback can use the published state, including another write. |
| Several calls with [verified targets](network.md) | A proof excluding every return path can remove the lock. |
| A response determines a later write | A transient guard can block reentry while the contract is inconsistent. |
| A [stable getter](../examples/fixed/OracleCache.lean) during a guarded update | A read can remain open if the proof shows that the intermediate writes cannot affect it. |

`STATICCALL` prevents writes. It can still read partial state. The default Fixed profile considers all entry points together. A single external call is insufficient reason to omit a guard. Publication also requires evidence about the state at the call and the work left when it returns.

## Require a full guard

If the observer must never call back, choose a full guard for the supported Fixed contract. Build and verify with matching flags.

```sh
src=examples/fixed/PublishPair.lean
out=.work/GuardedPair
hence build "$src" "$out" --engine fixed --guarded --trust native
hence verify "$src" "$out" --engine fixed --guarded --trust native
```

A full guard blocks reads and writes while held. In a [flash loan](flash-policy.md), an explicit callback phase instead permits the named borrower to invoke the repayment handler. Neither policy protects data that another contract exposes independently.

See [Reentrancy and state visibility](reentrancy.md) for the execution model, compiler rules and reproducible callback tests.
