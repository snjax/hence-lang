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

`Linked.lean` also delivers `ProjectSymbolic.StaticAdmission` alongside
`ProjectSymbolic.Family`. Both use the same successful deployments, declared
roles and constructor-selected addresses. Use
[`StaticAdmission.journal`](../FormalEVM/IR/Auto/Batch/ProjectAdmission.lean)
to obtain the linked journal and its audit for any finite list of calls
satisfying `ProjectSymbolic.eligible`. The predicate checks only addresses,
message fields and ABI-derived client allowance keys. It never executes a
transaction or looks at a receipt.

Each entry must call the client or a declared provider directly with zero
value, no fee settlement and `keep = true`. Gas, caller, calldata, opening
and static mode can vary. Malformed inputs and reverted calls are included.
For a paired client the predicate checks key separation on client requests.
For a scalar client this key set is empty. Provider and client DSL audits
retain their own separation checks on actual visits, including nested calls.
The original dynamic admission theorem remains available for other inputs.

This mode shares the Fixed replay envelope. Assume valid transactions,
external senders, zero value, empty access lists, supplied deployment addresses
and timestamps, and a coinbase outside the project. It does not establish
nonce-derived CREATE addresses or ETH fee settlement. A revert is a valid
outcome when the model agrees. Failed creation or unsupported execution
rejects the certificate.

## Regression checks

```sh
lake build FormalEVM.IR.Auto.Batch.ProjectExecution FormalEVM.IR.Auto.Batch.ProjectAdmission
lake env lean --trust=0 scripts/TestProjectAdmission.lean
lake env lean --trust=0 scripts/TestProjectExecution.lean
python3 -B scripts/test_fixed_project_inputs.py --linked
```

The linked test compares both independent execution reports with the original
Anvil observations, allowance keys and gas. It also isolates a reverted child
call, rejects an explicit scope missing its only key and checks that swapping
provider roles fails.
