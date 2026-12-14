# Quota deployment and upgrade

[Quota](../DSL/Examples/Quota.lean) has a configuration phase and a spending
phase. Its administrator may assign per-account limits before the transition.
The one-way upgrade freezes all limits. A caller may then spend only their own
remaining allowance. The public view returns the remaining allowance in both phases.

| Image | Initcode bytes | Runtime bytes | Purpose |
| --- | ---: | ---: | --- |
| `quota` | 236 | 211 | Both phases in one contract, also the first delegated implementation |
| `quota2` | 125 | 100 | Spending and views for the second delegated implementation |
| `quota3` | 215 | 190 | Alternative second implementation for V2 consumption and a further V3 migration |
| `proxy` | 93 | 68 | Dispatch by version to two fixed addresses |

The [parity proof](Third/Parity.lean) checks equal outcomes and gas on the
two legacy selectors for both second implementations. It covers malformed
inputs, warm storage, static calls and arbitrary gas budgets. The V2 and
V3 dispatchers group their checks differently. For `rebase()` a nonzero
value can reach the administrator load before reverting. For `consume`
the tentative sum is computed before comparing the amount against the exact
remaining allowance. Only a fitting sum reaches the write.

## Build a checked deployment bundle

The [template](Template.lean) takes four distinct addresses above the Cancun
precompiles (10) and one fixed policy. `spending` allows the transition from
V1 to V2. `reporting` also allows the one-time transition to V3. Both
policies use the same [Quota DSL](../DSL/Examples/Quota.lean) for V1 and V2.
The second policy adds [QuotaRebase and QuotaReport](../DSL/Examples/QuotaReport.lean).
The eligible methods in each phase follow from these declarations and the
proved access conditions. An interface lists methods that can succeed in that
phase, subject to identity, storage, static mode, value, depth and gas.

From the repository root, choose unused output paths. These sample addresses
are for a local model. Supply correctly derived deployment addresses when
preparing a real instance.

```sh
python3 scripts/quota.py build --policy reporting --creator 0x201 --proxy 0x300 \
  --first 0x401 --second 0x402 --out .work/quota
python3 scripts/quota.py verify --policy reporting --creator 0x201 --proxy 0x300 \
  --first 0x401 --second 0x402 --out .work/quota
python3 scripts/test_quota.py -v
```

* `manifest.json` records the deployment order, gas amounts in the creation
  model, destinations, selectors and SHA256 hashes. The three pairs of
  `*.init.hex` and `*.runtime.hex` contain the exact byte strings.
* `abi.json` is the union of the external interfaces. `v1.abi.json`,
  `v2.abi.json` and optionally `v3.abi.json` are the phase-specific ABIs.
* `storage.json` gives the route and administrator slots. For an address
  interpreted as a natural number, add `accountStride * address` to
  `grantBase` or `debitBase` to obtain the corresponding key. The optional
  V3 marker is a decimal string to preserve all bits in JavaScript.
* `Certificate.lean` specializes `Template.certified` to this deployment.
  It pins the three images, addresses, gas, signatures, phase selectors
  and layout fields. The theorem covers actual deployment at fresh
  destinations and all subsequent invocations in the model. The package
  refers to this checkout for the proof library.

`build` refuses an existing destination. `verify` takes the expected policy
and addresses from the command line and regenerates the bundle independently
of the input directory. Both commands compare the images against the
assembler, check the freshly generated specialization in Lean and inspect
the proof dependencies. JSON formatting and filesystem operations are
outside the proof. Verification compares every file byte for byte and
rejects symlinks and extra files. It never runs code from the bundle.
Neither command submits transactions or checks live chain state.

## Reproduce

Run from the repository root.

```sh
python3 FormalEVM/Upgrade/build.py --check
lake build FormalEVM.Upgrade.Proxy.Migration FormalEVM.Upgrade.Third.Scenario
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

## Optional third phase

For a new proxy with reporting, deploy `quota.init.hex` and `quota3.init.hex`
before linking the same 68-byte proxy. This profile must be chosen at
deployment. Existing proxies linked to `quota2` retain their original behavior.

The [reporting DSL](../DSL/Examples/QuotaReport.lean) exposes remaining
units and expenditure in thousandths. The administrator invokes `rebase()`
once after `upgrade()`. The migration sets bit 160 of the admin word.
Slot 0 stays at 2 to keep routing to the pinned second implementation.
Every old pair of counters immediately admits a new interpretation.
For a grant of 99 and a debit of 9, the new `available` is 90 and
`spentMilli` is 9000. A subsequent debit of 90 returns the same empty
success data as before and makes the report 99000. The new units affect
reporting only. Spending still accepts whole units.

[Rebase](Third/Rebase.lean) defines the storage relation directly over
the new schema. `ReportRep.agree` proves uniqueness of every account field.
`Ready.migrated` proves authorization, the one-word frame and preservation
of all remaining rights. [After.rights and After.reports](Third/Migration.lean)
count successful calls beginning with the V1 upgrade, including all V2
expenditure before migration. They cover all later inputs and give the
exact return bytes and success threshold for each recognized request.
[Scenario](Third/Scenario.lean) exercises two users, both migrations, views,
static calls and refusals in the executable world evaluator.

The reusable [proxy run theorem](Proxy/Execute.lean) takes a selected
implementation image and a bound on return data. The [gas transformer](Proxy/Access.lean)
lifts the implementation's own threshold to the complete delegated call.
The reporting profile proves those obligations without re-proving proxy opcodes.
Both verified implementations require an empty revert or a result of at most
32 bytes for this forwarding sequence. [gasParity](Third/Parity.lean) proves
that on either original spending or view selector, replacing `quota2`
with `quota3` gives the identical implementation receipt, including gas,
for the same input and initial storage. The extra 86 runtime bytes are
paid at deployment. The comparison excludes other selectors.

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
to replace an implementation with an arbitrary new image. The second
implementation is certified under its phase and storage invariants supplied
by the proxy. Direct calls to the implementation address use its own storage.
The proxy theorem
assumes its own frame has the proxy as storage owner and code address.
Between invocations, the transaction environment may refresh gas accounting,
warm sets and unrelated accounts while retaining the three code images and
proxy storage. Creation uses the fresh-destination transaction projection of
[EVM.Deployment](../EVM/Deployment.lean). Transaction validation, address
derivation, sender nonce and fee settlement are outside that projection.
