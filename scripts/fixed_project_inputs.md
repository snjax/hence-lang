# Executing Fixed projects from requests

Add the following field to a project manifest such as `examples/fixed/Pool.json`.
The role of the client can be any name distinct from the provider names in the
rules. Use the same spelling in the deployment request.

```json
"history": {"inputs": true, "clientRole": "pool", "file": "requests.json"}
```

The file contains one JSON array in execution order. Each object supplies
`from` and `to` as 20-byte hex addresses, `input` as hex bytes, and integer
`gasLimit` and `timestamp`. A deployment has the additional field `role`.
Its input contains just the ABI constructor arguments, and `to` is the
address supplied by the deployment environment. Calls use full calldata.
Each deployment or call may carry an RPC `accessList` of objects containing
a 20-byte `address` and an array of 32-byte `storageKeys`. Omission means
`[]`. Fees count every entry, including duplicates. Warmth lasts one
transaction and is shared with its child calls. The separate `frameGas`
request format starts after intrinsic gas and rejects this field.
Unknown fields, including claimed gas usage, outputs, logs and nested
calls, are rejected.

Deploy each provider exactly once before deploying the client. The provider
roles can use identical code at distinct addresses. Calls to installed
providers may precede the client deployment, as in the Market inventory setup.
The checker verifies the provider addresses against the client constructor,
including role order. A request journal does not supply optimization weights.

## Allowance keys

Omit `clientScope` and `peerScope` to derive allowance keys directly in Lean.
Each unspecified domain comes from the same execution used by the network
proof. It includes direct calls before and after client deployment, children
entered during client calls and calls whose state changes were rolled back.
A scalar client has no allowance table. An explicit scope must include every
key of the corresponding execution. The build rejects a narrower scope.

The compiler retains the original general asset theorems and adds a scoped
version for the inferred domain. `PairScope.Minimal` proves that every domain
covering those requests contains all inferred keys. The criterion uses the
declared methods and ABI checks. A decoded call can contribute a key even if
it reverts before accessing storage. Reordering and repetition do not affect
which keys are needed.

In `project.json`, `history.scopes` lists observed requests and distinct
`[owner, spender]` pairs for each deployed role. Provider roles sharing one
compiled image use the union of their keys in that image's scoped theorem.
The concrete network proof still checks the addresses separately. The
`clientScopeSource` and `peerScopeSource` fields distinguish inferred
(`execution`), user-supplied (`explicit`) and scalar (`scalar`) cases.

## Running the examples

Run these commands from the project root to create examples for both networks.
The generator strips the answers from the recorded Anvil scenarios. The build
and verification commands read only the manifest, sources, rules, explicit
scopes and input journal.

```sh
python3 -B scripts/test_fixed_project_inputs.py --write .work/requests
python3 -B scripts/fem.py build .work/requests/Pool.json .work/requestPool --engine project --trust native
python3 -B scripts/fem.py verify .work/requests/Pool.json .work/requestPool --engine project --trust native
python3 -B scripts/fem.py build .work/requests/Market.json .work/requestMarket --engine project --trust native
python3 -B scripts/fem.py verify .work/requests/Market.json .work/requestMarket --engine project --trust native
```

The `history.execution` array in `project.json` reports each transaction in
order, with status, output, gas including intrinsic gas and capped refunds,
log count and child count. The gas total includes deployment. A parent's gas
already includes its children. The report is regenerated during verification.

`Linked.lean` binds the constructor arguments and call inputs to the checked
initcode and runtime. Lean executes the transactions, then independently
checks role bindings, client DSL results, tracked storage and events, and the
network theorem for the deployed providers and client. Admission and key
separation are checked on the concrete trace. Native computation is trusted
under `--trust native`.

## Arbitrary future calls

`Linked.lean` delivers
[`ProjectSymbolic.Automatic`](../FormalEVM/IR/Auto/Batch/ProjectDirect.lean)
for every finite sequence of direct calls after a fresh deployment. The
constructors must succeed at distinct ordinary addresses with external
creators and the client must select the declared provider addresses in
order. This symbolic deployment prefix contains no intervening calls.

For each checked history the compiler also produces
[`ProjectSymbolic.AutomaticAfter`](../FormalEVM/IR/Auto/Batch/ProjectAfter.lean).
It starts immediately after the first successful client CREATE. Token
balances and allowances already include the verified setup prefix, such as
Market's inventory transfers and approvals. The theorem replaces the
recorded suffix by any finite list of direct calls. To extend the actual
history, prepend its recorded suffix to those calls. The compiler preserves
`ProjectNetwork.Replayed` for the original suffix and its receipts.

Each provider's key check spans both the calls before activation and the
direct and nested frames of the new continuation, at that provider's address.
The bootstrap check requires that setup calls to other contracts never
enter the protected provider. The linked local tokens meet that condition.

`ProjectSymbolic.directCalls` requires a zero-value call to the client or
one of its declared providers, with code at that address, no fee settlement
and `keep = true`. Gas, caller, calldata, opening and static mode may vary.
The theorem takes no receipt, manually enumerated allowance keys or dynamic
admission premise. It first derives the client's direct keys from the ABI,
then obtains the actual journal and derives keys separately for each address
from its direct and nested frames. Reverted frames still contribute keys.
Malformed calldata is handled by the same ABI guards as the certificate.

The result gives the client and each provider's DSL projection, including
agreement with final storage, or exhibits two distinct ABI-derived pairs
at one address with the same physical `LP.limit` slot. The latter case
gives no DSL guarantee. Slot equality includes the table prefix, so it
can occur even for different hash outputs. The concrete replay rejects
such collisions. `ProjectSymbolic.Family` and
[`StaticAdmission.journal`](../FormalEVM/IR/Auto/Batch/ProjectAdmission.lean)
remain available for callers using the lower-level admission checks.

This mode shares the Fixed replay envelope. Assume valid transactions,
external senders, zero value, supplied deployment addresses
and timestamps, and a coinbase outside the project. It does not establish
nonce-derived CREATE addresses or ETH fee settlement. A revert is a valid
outcome when the model agrees. Failed creation or unsupported execution
rejects the certificate.

## Regression checks

```sh
lake build FormalEVM.IR.Auto.Batch.ProjectExecution FormalEVM.IR.Auto.Batch.ProjectAfter
lake env lean --trust=0 scripts/TestProjectAdmission.lean
lake env lean --trust=0 scripts/TestProjectDirect.lean
lake env lean --trust=0 scripts/TestProjectExecution.lean
python3 -B scripts/test_fixed_project_inputs.py --linked
```

The linked test compares both independent execution reports with the original
Anvil observations, allowance keys and gas. It also isolates a reverted child
call alongside malformed client and provider inputs, rejects an explicit
scope missing its only key and checks that swapping provider roles or
dropping provider setup calls from the certified domain fails.
