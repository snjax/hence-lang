# Quota deployment and upgrade

[Quota](../DSL/Examples/Quota.lean) has a configuration phase and a spending
phase. Its administrator may assign per-account limits before the transition.
The one-way upgrade freezes all limits. A caller may then spend only their own
remaining allowance. The public view returns the remaining allowance in both phases.

| Image | Initcode bytes | Runtime bytes | Purpose |
| --- | ---: | ---: | --- |
| `quota` | 251 | 226 | Both phases in one contract, also the first delegated implementation |
| `quota2` | 143 | 118 | Spending and views for the second delegated implementation |
| `proxy` | 93 | 68 | Dispatch by version to two fixed addresses |

## Reproduce

Run from the repository root.

```sh
python3 FormalEVM/Upgrade/build.py --check
lake build FormalEVM.Upgrade.Proxy.Migration
python3 scripts/upgrade.py --link 0x401 0x402 --image FormalEVM/Upgrade/proxy.init.hex
```

For the single-contract profile, the deployment artifact is
`quota.init.hex`. The admin is the creator. For the proxy profile, the first
two deployments use `quota.init.hex` and `quota2.init.hex`. Link the actual
implementation addresses in that order. The sample addresses below match the
checked-in proxy fixture.

```sh
python3 scripts/upgrade.py --link 0x401 0x402 > .lake/linked-proxy.hex
```

The command validates both the proposed creation and runtime bytes against
the address-parametric Lean definitions before writing the hex string to
stdout. Supplying `--image FILE` checks an existing proposal. Reversing the
addresses while keeping the same bytes must fail. The linker performs no
network operation. Binding to the deployed code requires the addresses to
contain the certified images. [Creation](Proxy/Creation.lean) constructs that
ledger with three verified deployment receipts at distinct vacant addresses.

## Proof boundaries

* [Dispatch](Dispatch.lean) relates raw calldata and value to the declared
  ABI. [Methods](Methods.lean) relates every decoded request to the DSL
  including typed outcomes, storage, logs, static mode, and gas.
  [History](History.lean) carries the resulting representation through calls.
* [Rights](Rights.lean) gives independent allowed-call predicates and exact
  effects for both phases. Slot 0 holds the version, slot 1 the administrator.
  The limit and spent counter for address `a` occupy `2 + 2*a` and `3 + 2*a`.
  The reserved spent counter is zero in every reachable configuration state.
  [Migration](Migrate.lean) proves the one-word change against
  [Quota.switchStorage](../World/Examples/Quota.lean).
* [Execution](Proxy/Execute.lean) follows the literal proxy bytecode through
  DELEGATECALL and the selected implementation from the live ledger.
  [Access](Proxy/Access.lean) proves an exact success threshold including the
  EIP-150 cap, storage stipend check and parent return cost. On any failure
  the entire invocation rolls back, including a successful child.
* [Proxy histories](Proxy/History.lean) preserve code, nonces, ETH balances
  in the entered frame, logs and other accounts' storage.
  [After.rights](Proxy/Migration.lean) relates each user's original limit to
  the sum of that user's successful consume calls over every future history.
  It gives both the remaining entitlement and the exact returned view bytes.

The proof covers a predefined pair of implementations. There is no facility
to replace an implementation with an arbitrary new image. `quota2` is only
certified under the phase-2 storage invariant supplied by the proxy. Direct
calls to the implementation address use its own storage. The proxy theorem
assumes its own frame has the proxy as storage owner and code address.
Between invocations, the transaction environment may refresh gas accounting,
warm sets and unrelated accounts while retaining the three code images and
proxy storage. Creation uses the fresh-destination transaction projection of
[EVM.Deployment](../EVM/Deployment.lean). Transaction validation, address
derivation, sender nonce and fee settlement are outside that projection.
