# Verifying a network of contracts

What happens if the first external call succeeds and the second fails? In [PublishBatch](../examples/fixed/PublishBatch.lean), both calls reach a receiver that also calls a counter. A failed batch must undo the changes in all three contracts.

```lean
external recordBoth(a : uint256, b : uint256) => do
  requireTrue s.service Receiver.record(a)
  requireTrue s.service Receiver.record(b)
  update s { last = b }
```

## Follow the writes

The [manifest](../examples/fixed/PublishBatch.network.json) fixes the receiver at address 1024 and the counter at 512. The receiver records each value as a byte and rejects zero. Call `recordBoth(a, b)` with each pair in order, then call the counter directly. Read the client’s last value, the receiver’s bytes and the counter after each request.

| Input | Result | Last | Bytes | Count |
|---|---|---:|---:|---:|
| `(5, 0)` | Revert | 0 | `0x00` | 0 |
| `(7, 11)` | Success | 11 | `0x070b` | 2 |
| `(1, 0)` | Revert | 11 | `0x070b` | 2 |
| `(0, 2)` | Revert | 11 | `0x070b` | 2 |
| Counter | Success | 11 | `0x070b` | 3 |

On the third request, the receiver has already recorded 1 when the second call fails. The EVM rolls the whole batch back to the end of the previous request. A separate transaction can still change the counter independently.

## Build and check

```sh
src=examples/fixed/PublishBatch.lean
peers=examples/fixed/PublishBatch.network.json
out=.work/PublishBatch
hence build "$src" "$out" --engine fixed --closed-peers "$peers" --trust native
hence verify "$src" "$out" --engine fixed --closed-peers "$peers" --trust native
```

Inspect `network` in `assumptions.json`. Only client slot 1, receiver slot 0 and counter slot 2 can change in persistent storage. From a source checkout with [Anvil installed](gas.md#how-to-reproduce), run `python3 scripts/test_network_certificate.py --anvil` to replay the table and check rejection of an altered write set.

## When the lock can go

The ABI alone leaves open the possibility that the receiver calls back into the client. Here Lean checks the runtime bytes of all three contracts. Every nested call moves forward in the order `client → receiver → counter`. The client may call the receiver twice, but no descendant can reach a suspended caller, even through a static call. Hence can omit the [reentrancy lock](reentrancy-guide.md).

In the manifest, `targets` maps client slot numbers to addresses. The `code` map gives runtime bytes in hex without `0x`, keyed by decimal address. The client must have its own address. The certificate assumes these exact deployments. The client does not repeat the code check at runtime. Rebuild and verify after any upgrade. Cycles, unresolved targets, delegation and unsupported code fail this check.

## What is preserved

The [network proof](../Hence/World/NetworkFrame.lean) covers arbitrary calldata and gas, direct entry at any participant, nested calls and finite sequences of requests. Failure rolls back the frame's journal, including successful children. Each suspended caller retains its storage. Any relationship determined entirely by slots outside the write set holds throughout execution if it held initially.

For example, two immutable configuration values can stay equal across contracts. The last row of the table shows why the counter cannot serve as proof of the number of successful batches. Such a claim needs a separate argument about every way the counter can change.
