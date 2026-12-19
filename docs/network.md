# Verifying a network of contracts

[PublishBatch](../examples/fixed/PublishBatch.lean) makes two consecutive calls. With only the callee's ABI, the compiler must allow for callbacks. With the exact runtime bytes of every participant, it can prove isolation for the entire group and omit the lock. The manifest supplies the evidence. The compiler chooses the protection.

## A three-contract example

The [manifest](../examples/fixed/PublishBatch.network.json) maps client slot 0 to address 1024 and specifies the runtime code at addresses 1024 and 512. Calls follow `PublishBatch → 1024 → 512`. Contract 1024 accumulates values in slot 0. Contract 512 increments a counter in slot 2.

```sh
python3 scripts/hence.py build examples/fixed/PublishBatch.lean /tmp/publish-network \
  --closed-peers examples/fixed/PublishBatch.network.json --trust native
python3 scripts/hence.py verify examples/fixed/PublishBatch.lean /tmp/publish-network \
  --closed-peers examples/fixed/PublishBatch.network.json --trust native
```

In `targets`, keys are client slot numbers and values are addresses. In `code`, keys are addresses and values are runtime bytes in hex without `0x`. All keys use decimal notation. Deployment must install exactly the listed code. The client must have a distinct address. A code replacement or upgrade requires a fresh certificate. The generated contract does not recheck the network's code on every call.

## What the certificate guarantees

[NetworkFrame.Guarantee](../Hence/World/NetworkFrame.lean) is part of `Request.delivered`. It covers entry through the client and direct entry to any listed contract. Each root must execute its own code. All participants share an EVM journal. The following properties hold at every reachable execution prefix and on return for arbitrary gas and calldata.

* Every frame belongs to the group. A call starting at a listed peer can reach only listed peers. No third party gains control during the operation.
* Each child has strictly higher rank than its parent. Descendants cannot reenter an active owner, even through `STATICCALL`. Consecutive calls after return are allowed.
* Each suspended ancestor retains its persistent and transient storage, including mutable fields. The reference ETH balance accounts for the value transferred on entry to the child.
* A failed frame restores its entire input journal. Root failure rolls back even successful children. The observation history still records the calls.
* One set of writable keys covers the group. Here only `(client, 1)`, `(1024, 0)` and `(512, 2)` can change. Direct entry to a peer preserves all client storage. Every storage relation independent of the writable keys holds throughout execution if it held initially.

For any finite sequence of calls, `NetworkFrame.History` proves that `Execution.series` produces all corresponding receipts. Any group member can be the root of each call. `Opening.enter` clears transient storage for a new transaction and reuses the previous journal within the same transaction. Code installation is a precondition on the initial state. Every step preserves the code map and the shared write boundary relative to that state. The prefix guarantees apply to each call tree.

Let `W` be the set of writable keys and `S[address, slot]` the storage map. The preservation property is

```text
Independent(I, W) ≡ ∀ x y, (∀ k ∉ W, y[k] = x[k]) → I(x) → I(y)
Preserved(W, S₀, S) ≡ (∀ k ∉ W, S[k] = S₀[k])
                  ∧ (∀ I, Independent(I, W) → I(S₀) → I(S))
```

For example, two configuration values in different contracts stay equal if both lie outside the write set and start equal. Equality between total debt and a mutable balance needs a separate proof of both contracts' transitions. Group members can observe the effects of earlier calls. Each economic invariant over mutable state needs its own argument.

## Reproduce the check

The [generator](../scripts/network_certificate.py) proposes a vertex order and lists of writable words. Lean checks actual targets, execution paths and slots. Inspect `network` in `assumptions.json` to see the lists. The build rejects cycles, dynamic targets, delegation, unsupported code and unproved write sets. This conservative check can also reject unreachable code. Omitting manifest entries cannot hide a cycle or an unknown target.

```sh
python3 scripts/test_network_certificate.py --anvil
```

The [test](../scripts/test_network_certificate.py) builds and reverifies the package, then checks rejection of a modified write set. On a local EVM it covers success, failures on the first and second calls, rollback across all three contracts and direct entry to the last contract. [Lean tests](../tests/NetworkFrame.lean) cover reversed edges, delegation, writes before revert and cycles involving reads.
