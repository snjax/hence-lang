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
Explicit scopes constrain observed keys, including keys touched by reverted
calls. Leave them out for automatic key separation on this execution. A
request journal does not supply optimization weights.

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
separation are checked on the concrete trace. The theorem for arbitrary future
journals still requires its own premises. Native computation is trusted under
`--trust native`.

This mode shares the Fixed replay envelope. Assume valid transactions,
external senders, zero value, empty access lists, supplied deployment addresses
and timestamps, and a coinbase outside the project. It does not establish
nonce-derived CREATE addresses or ETH fee settlement. A revert is a valid
outcome when the model agrees. Failed creation or unsupported execution
rejects the certificate.

## Regression checks

```sh
lake build FormalEVM.IR.Auto.Batch.ProjectExecution
lake env lean --trust=0 scripts/TestProjectExecution.lean
python3 -B scripts/test_fixed_project_inputs.py --linked
```

The linked test compares both independent execution reports with the original
Anvil observations and gas, then checks that swapping provider roles fails.
