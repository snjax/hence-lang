# Verifying a SharePool upgrade

[Pool.json](../examples/fixed/Pool.json) contains a pool of 13 methods. [PoolV2.json](../examples/fixed/PoolV2.json) [SharePool](../examples/fixed/v2/SharePool.lean) client adds reading `totalSupply()` from the existing `supply` field. `Token` provider, `coinX` and `coinY` roles, rules and key areas remain the same.

## Launch

Run the root repository around the project, you need two new directories to build, and you need the free `PoolUpgrade.lean` file names and `PoolUpgrade.lean.trust.json` report names to output the proof.

```sh
python3 scripts/hence.py build examples/fixed/Pool.json .work/pool-old --engine project --trust native
python3 scripts/hence.py build examples/fixed/PoolV2.json .work/pool-new --engine project --trust native
python3 scripts/verify_project_upgrade.py \
  examples/fixed/Pool.json .work/pool-old \
  examples/fixed/PoolV2.json .work/pool-new \
  --trust native --out .work/PoolUpgrade.lean
```

Manifestoes and all their source must come from a trusted place outside of package catalogs. The verifier plays both projects and checks all files, including `Linked.lean` and trust reports. If the source, name, optimization settings, and load forecast data match, the generator compiles the contract once for both versions. Each project is independently audited. The code from the transmitted packages is not executed. In `--trust native`, verification allows for the calculation of `native_decide`. The report lists the facts used.

## What's being tested

* For the client, the exact bytes of creation and execution of both versions, the original ABI and the results of previous methods are checked with the same request and responses from external contracts. Comparisons include failures and events. The gas cost may change.
* When you replace the code at the transaction boundary, the state, the full set of balances, allowances, invariant and role bindings are saved. For each role, the address, the list of required methods and bytes of the creation and execution of the token match. The constructor of the second version is not called again.
* For the new `Nat` field, you can take a pre-announced zero slot. For example, after the last `state` in the first version, specify `reserve 2`, and in the second add `state fee : Nat` and reduce the reserve to `reserve 1`. The scalar fields and reserve are physically located in front of the balance. `PairHistory.Reserved` guarantees zero contents for each backup slot for any relevant storage model. `ReservedTransition` checks that all added fields are zero, and after any changes in these fields, the projection into the old model retains the roles. Shift of the table, rearrangement of old fields and expansion without reserve are deflected.
* The `PairScope.Both` test uses a common set of queries for both versions. Actual access to the table must be placed in the covered keys. Without a given set, a separate key sharing condition is required.

In each mode, [`ProjectNetwork.continuation`](../Hence/IR/Auto/Batch/ProjectContinuation.lean) connects the deployment to the entire client history. Addresses and parameters of constructors can be selected arbitrarily when executing `ProjectSymbolic.Valid`, matching roles and selecting these addresses by the client constructor (`Selects`). Each of the two finite query sequences requires successful `ServiceRoots.admission` validation. The second sequence begins immediately after the code is replaced. Storage, ETH, address counters and the code of the remaining contracts are stored at the time of replacement.

To infer an DSL match, `upgradeKeys` checks slots separation to combine keys from both parts of the actual execution. Two independent checks could miss the key collision from the first part with the key from the second. In a successful overall check, `Resume.Chain` connects the state from the first constructor to the pre-replacement state, its migration image, and the final storage. There is no need for files with sample requests.

For each instance of the token, [`ProjectNetwork.through`](../Hence/IR/Auto/Batch/ProjectProviders.lean) receives the same two execution sequences as the client. Two addresses with the same bytecode are checked separately. In splitting the keys, `Provider.keys` for all calls to a given address, `Provider.Chain` connects the constructor and initial permissions of the token to its state before the client is replaced, immediately after it, and after the second sequence. For local vendors, the absence of external calls in real bytecode is checked. For each vendor visit, the DSL transition is checked, including calls from subsequently cancelled transactions. A successful recording of a child call is visible before the revert parental frame. Only the recorded state is transferred across the border of migration. Proof is generated without `clientScope` and `peerScope` files. In this mode, checking the key division of a particular sequence remains a condition of the theorem.

`PairHistory.Upgrade` connects direct client calls before and after the `Coverage.SupportedSeries` condition is replaced with external calls. If `clientScope` is requested, the certificate also includes `Asset.MixedUpgrade`. This rule uses the same bytes, plans, routing tables, and method indices as the main proof. It links the actual execution before and after the replacement, including direct calls to local tokens between client calls. The second series begins with the storage and address counters from the first series.

The `Asset.MixedUpgrade` has clear conditions. All root calls execute their own code. Each root address other than the client must be checked by the local code and not be a precompilation. The client keys must be included in the common verified domain. The addresses of the providers must be different from the client’s address, and the code installed when creating the pool must match the verified images. Preservation of these images when replaced is automatically proven. For the called providers, the absence of attachments via `Remote.Services Remote.quiet` is confirmed.

In the case of `clientScope` and `peerScope`, the overall certificate also includes `TokenAccounts`. The verifier combines token requests from both versions and their additional checks. Each provider is verified by its own bytecode, ABI, and state location. `Asset.ThroughUpgrade` is applicable to both series of calls with the same proven rule `Remote.Services`. At the substitution boundary, the same token state is used in both series. Direct calls to the token, transfers at the request of the client and reverts are taken into account. The permission issued before the update can be used after it.

Prior to the beginning of the first series, an `Origin` is required for each affected address of the verified token. This is the deployment and the initial history leading to the appropriate repository. All keys of the initial history and two series must be in the verified area of the provider. A second `Origin` is not required at the boundary. For local providers with direct entry, verification uses a zero time slot at the start of execution and at the transaction boundary. In the absence of the key area of the `TokenAccounts` token, the certificate is not included.

The economic rules of the project are tested separately in each `Linked.lean`, and these theorems describe a direct code change at the transaction boundary.

## Token Histories When Updating Through Proxies

To add `upgrade()` proxy call verification to the certificate, specify the administrator address and addresses of both implementations in order.

```sh
python3 scripts/verify_project_upgrade.py \
  examples/fixed/Pool.json .work/pool-old \
  examples/fixed/PoolV2.json .work/pool-new \
  --trust native --out .work/PoolProxy.lean \
  --proxy-config 0x000000000000000000000000000000000000004d \
                 0x0000000000000000000000000000000000000259 \
                 0x000000000000000000000000000000000000025a
```

The generator builds `proxyInit` bytes and `proxyConfig.runtime` code. The Lean checks them against the original constructor and checks that both versions leave the `upgrade()` selector free. [`Proxy.via`](../Hence/IR/Auto/Batch/ProjectProxy.lean) uses the same provider images and two implementations as the main certificate. You need a correct `ProjectSymbolic.Valid` deployment history, matching roles, and the choice of provider addresses by the proxy constructor.

For two journals that have passed `ServiceRoots.admission`, a separate `upgrade()` transaction is executed between them without ETH and fee. The sender, initial access status and gas budget are arbitrary. Only an administrator with sufficient gas successfully records a unit in the slot version. When you refuse, the value is retained. In both cases, the code, permanent token storage and other slots proxies do not change, there are no child calls. The second log begins with the actual result of the transaction.

For each local token, verifying the `Provider.keys` split throughout history gives `Provider.Chain`, including temporary transfers when revert parental calls. The statement remains conditional on the division of keys. It does not prove that a client’s DSL client’s delegated methods are consistent, that the slot version is inviolable whenever a client calls, that it has end-to-end economic properties, or that it is deployed on a real network.

## Proxies with reentrancy protection

Add `--gated-proxy` to the `--proxy-config ADMIN FIRST SECOND` team. The option changes the bytes of creating and executing a proxy. At the open entry, a lock check costs 115 units of gas. With a lock installed, any input, including reading, calling yourself and `upgrade()`, ends with an exception on a budget less than 120 or an empty revert on a sufficient budget. The certificate checks the response length limit of 100 bytes for both versions.

[GuardedNetwork](../Hence/IR/Auto/Batch/GuardedNetwork.lean) connects delegated methods and local tokens with a single history. After successful deployments with verified addresses and images, direct token and proxy calls can be alternated, including several update attempts. The root address of the implementation address is outside this rule. Enclosed calls, cancelled effects and token tolerances are verified on the same receipts. The transition state is determined by the existing proxy storage and the proven migration function.

`Valid`, Role Match, and `Selects` refer to deployment. For each subsequent call, a new transaction context is needed, where the code address is equal to the owner of the storage. An `networkFunding` check will take the sufficiency of funds out of inputs without ETH and fee. For the rest, it takes into account the balance after each executed prefix. Transaction signatures, exact nonces, validator payments, and economic properties between versions are not included in this statement.

The proxy slots checker uses its call options in both ABIs, including unsuccessful attempts. Verification of slots of each token takes real direct and nested access to this address. When different keys in a single slot match or match the slot version, the theorem establishes the existence of conflicting keys. In this branch, compliance with the affected DSL table is not guaranteed. Slots are checked outside of EVM.

## Regression

The first command checks the policy and binding of bytecode without running Lean. The second repeats the project check and checks for failure when repositioning roles and changing files.

```sh
python3 scripts/test_project_upgrade.py
python3 scripts/test_project_upgrade.py --packages .work/pool-old .work/pool-new
```

The `python3 scripts/test_project_upgrade.py --proxy --packages .work/pool-old .work/pool-new` command adds proxy byte verification and execution of both versions of SharePool in Lean. The test checks for faulty sender failures and gas shortages, successful upgrades, reverts after successful transfers in both versions, the use of previous allowances and the new `totalSupply()` method.

The `python3 scripts/test_project_upgrade.py --gated-proxy --packages .work/pool-old .work/pool-new` command is testing the protection option. Separate regression passes through `networkFunding` 16 requests to three addresses and checks for failures when trying to trigger an implementation directly, add a third-party address, swap storage, or continue a previous context.

The `python3 scripts/test_project_upgrade.py --reserve` command assembles two SharePool projects with different Token and FixedCredits providers. The new version takes up one slot for the `fee` and adds the `currentFee()`. The test checks the common certificate for two arbitrary valid journals and the revert when removing the reserve of the first version. A separate run in Lean performs four pre-replacement and seven after. It checks the zero fee, the transfer of shares under the old allowance, the balance of permits of all three contracts and zero residual slot. To run again with ready-made packages of this option, add `--packages OLD NEW`.

For a separate migration run with two different token implementations, run `python3 scripts/test_project_upgrade.py --multiple-tokens`. Both providers use direct input. [Token](../examples/fixed/Token.lean) and [FixedCredits](../tests/FixedCredits.lean) differ in the order of methods and offset the balance.

The `python3 scripts/test_project_upgrade.py --unscoped` command repeats this option without `clientScope` and `peerScope`, checks for a common theorem and no guarantees for predefined keys.

To check from scratch, use `python3 scripts/test_project_upgrade.py --linked`. To add a full check of finished packages to the overall run, pass `python3 scripts/compiler_regressions.py --upgrade-projects .work/pool-old .work/pool-new`.
