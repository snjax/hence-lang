# One value per owner

[SampleAccount](SampleAccount.hence) updates the moving average only for the sender of the current call. Any address can be sent to read.

```lean
contract SampleAccount {
  entity Account(owner: address) { total: UInt }

  external view read(who: Account) = who.total

  external update(y: UInt) {
    let user = Account(msg.sender)
    let n = (user.total + y) / 2
    user.total = n
    return n
  }
}
```

In ABI you get `read(address)` and `update(uint256)`, both return `uint256`. The code reads the owner through `CALLER`. The intermediate sum in the specification can take 257 bits. Calculating the average in EVM uses `AND`, `XOR`, `SHR` and `ADD`.

```sh
python3 scripts/cell.py examples/accounts/SampleAccount.hence --controls
python3 scripts/verify_cell.py examples/accounts/SampleAccount.hence .work/SampleAccount
```

The first call creates bytes, ABI, gas calculation and certificate. The second independently constructs the required theorem from the source and package files. The Lean kernel verifies the proof, and the `leanchecker` repeats the declaration check. In `--controls`, among other things, `SLOAD` and `SSTORE` keys are replaced in the creation and execution images.

## Generator boundaries

A single entity with a `UInt` field and two methods in the specified order are allowed. Methods and field can be renamed. The expression is selected from the supported [formula](../../Hence/IR/Formula.lean) over the current number and argument. Explicit verification of `require n <= 2^256 - 1` is permitted. If there is no verification, an invalid ABI result results in a revert. The slots space from zero to `2^160 - 1` is allotted to this field. Senior slots are saved on any call.

| Source | Update | Runtime, byte | Deployment | Sufficient frame gas |
| --- | --- | ---: | ---: | ---: |
| [SampleAccount](SampleAccount.hence) | `(x + y) / 2` | 77 | 69 959 | 22 207 |
| [SumAccount](SumAccount.hence) | `x + y` | 76 | 69 743 | 22 211 |
| [CheckedAccount](CheckedAccount.hence) | `x + y` with explicit verification | 76 | 69 743 | 22 211 |
| [MixedAccount](MixedAccount.hence) | `y + x / y` | 82 | 71 041 | 22 231 |

Deployment is indicated for an empty access list. Sufficient frame gas covers the most expensive crossing. The exact expense for any input and budget is set by [receipt](../../Hence/Proof/Account/Receipt.lean). For example, when overflowing and `STATICCALL`, an explicit check in `CheckedAccount` gives `REVERT` before accessing the record. In `SumAccount`, the recording attempt is prohibited and the frame ends with an exception. Both versions keep a fortune. In `MixedAccount`, the zero divisor is checked before reading the storage.

For such a transfer, [optimizer](../../scripts/inline.py) must construct [proof](../../Hence/Proof/Account/Early/Backend.lean) for any two words `x` and `y`. Computation over `UInt` must be uncertain exactly at `y = 0`. In this case, the test can be combined with the ABI test and do with one conditional transition. Overflow checks remain at the starting point. If the divider is `x` dependent, as in `x / y + y / x`, the optimizer saves the reading of the cell.

The `--standard` flag leaves a separate argument check after checking the ABI. For the `MixedAccount`, it saves 9 gases on a short `update` call, but adds 4 bytes to the code, 8 gases on a successful upgrade, and 4 gases at zero divisor. Both options are checked from one source.

```sh
python3 scripts/cell.py examples/accounts/MixedAccount.hence --standard --output .work/MixedSeparate --controls
python3 scripts/verify_cell.py examples/accounts/MixedAccount.hence .work/MixedSeparate
python3 scripts/test_account_gate.py
```

## What's proven

[Dispatcher](../../Hence/Proof/Account/Dispatch.lean) checks the selector, zero call value, minimum length, and higher bits of the address to read. Additional bytes are permissible. A separate [proof](../../Hence/Proof/Account/Certified.lean) closes all other requests and associates specific bytes with the declaration.

After [deployment](../../Hence/Proof/Account/Launch.lean), all numbers are zero. For any finite history of direct references to this copy, the words read are determined by the confirmed updates of their owners. The sequence of received inputs is restored from personnel and receipts. Deflected calls don't get into it.

The [Reverse theorem](../../Hence/Proof/Account/Reachable.lean) implements any valid sequence of model updates with exact byte calls with canonical ABI and sufficient gas. In `SampleAccount`, all sequences of ABI addresses and arguments are permissible. For both amounts, it is sufficient and necessary that the amount for each owner is less than `2^256`.

In [separate mathematical specification](../../Hence/DSL/Account/Properties.lean) for the mean proved the limit of accumulated rounding. Each owner after `k` updates has the exact value equal to the stored plus `r / 2^k`, where `0 ≤ r < 2^k`. [Link to bytes](../../Hence/Proof/Account/Properties.lean) transfers this boundary to the returned values and the final storage. To test all four examples, run `lake build`, then `python3 scripts/check_cells.py`, along with specific consequences.

The [Measurements on Anvil](../../bench/accounts.md) covers four options. Compared to the best result for each call, all 72 reads are cheaper on 19 gas. Among the successful 10 call records, `MixedAccount` is cheaper on 16 gas, the remaining 39 is cheaper on 3 gases. In case of failures, there is a win in 19 out of 319 cases. In `MixedAccount`, zero divisor failure is cheaper by 10 gas.

## Compatibility of the two implementations

`SumAccount` and `CheckedAccount` store the amount at the sender's address and provide the same ABI. The second contract explicitly checks for the amount overflow. [Proof builder](../../scripts/account_upgrade.py) reads both specifications and separately compiled packages.

```sh
python3 scripts/cell.py examples/accounts/SumAccount.hence
python3 scripts/cell.py examples/accounts/CheckedAccount.hence
python3 scripts/account_upgrade.py examples/accounts/SumAccount.hence examples/accounts/CheckedAccount.hence --out .work/Pair
python3 scripts/account_upgrade.py examples/accounts/SumAccount.hence examples/accounts/CheckedAccount.hence --check .work/Pair
```

With the same contract names, paths to different packages can be specified via `--first` and `--second`. Both sources receive separate namespaces. For each, the statement about bytes, methods, and execution cost is rebuilt. In `--check`, the pair’s files are compared to newly obtained proof.

Theorem `Hence.upgradeChecked` requires [Pair](../../Hence/Proof/Account/Pair.lean). It includes both certificates, matching formulas, field and method names, saving successful calls and [history](../../Hence/Proof/Account/Migration.lean) in both directions. For example, after a version change, you can continue working with previously accumulated amounts, and all accepted updates are still reproduced on the first version. The balances of all owners are saved without searching addresses. Gas cost and types of failures may vary.

`SampleAccount` with the same ABI updates the average. When trying to link it to `CheckedAccount`, Lean rejects the proof of the general formula. Verification requires matching expressions after disclosure of definitions. A different formula, unit change, or storage arrangement would require a separate migration theorem.

In this pair, the version changes at the call border via `rebind`. Update permission and proxy code are not included in `Pair`. An example of executing a code change through a proxy is in [Quota](../../Hence/Upgrade/README.md).

## Changing the version on the deployed proxy

After you build the `SumAccount` and `CheckedAccount`, generate a set of two implementations and a proxy. The example uses the first address of the Anvil local area network.

```sh
python3 scripts/account_proxy.py examples/accounts/SumAccount.hence examples/accounts/CheckedAccount.hence \
  --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266 --nonce 0 --out .work/Proxy
python3 scripts/account_proxy.py examples/accounts/SumAccount.hence examples/accounts/CheckedAccount.hence \
  --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266 --nonce 0 --check .work/Proxy
python3 bench/account_proxy.py --bundle .work/Proxy
```

`plan.json` lists the sender and three consecutive nonces, addresses, SHA-256, and budgets. First, two implementations are created, then a proxy. The administrator can be set via `--admin`, by default they will be the sender. Implementation and administrator addresses are fixed in 119 bytes of proxy executable code. In the proxy repository, address-sized keys are given to owners, and the last `2^256 − 1` key stores the version. The `upgrade()` call includes a second implementation. Re-energizing is permissible. You can't go back to the first one with this ABI.

In `Plan.lean`, `Hence.AccountBundle.prepared`'s theorem connects precise bytes, [address-calculation](../../Hence/EVM/CreateAddress.lean), certificates of both versions, state compatibility, and [proxying](../../Hence/Proof/Account/Proxy/Certified.lean). For given budgets with empty access lists and free addresses (zero nonce, empty code), it proves three successful runs and zero initial storage. Network-level inputs, including the validity and order of transactions, the availability of funds, and the relevance of the sender’s nonce, remain outside the model.

[History.](../../Hence/Proof/Account/Proxy/History.lean) covers any finite sequence of direct proxy calls, including those with arbitrary calldata and insufficient gas. If the version is successfully changed, the sender matches the administrator, the call value is zero and the static mode is turned off. For [delegation](../../Hence/Proof/Account/Proxy/Execute.lean), memory, depth, gas available to the child frame, result and revert are taken into account. The result for each address is calculated from the received updates and is consistent with both DSL models. The certificate does not apply to arbitrary third implementation code.

On the local example of deployment cost 69 743, 69 743 and 79 029 gas. The first switch cost 43 264, the second - 23 332. [Testing in Anvil](../../bench/account_proxy.py) compares package and installed bytes, 23 transactions, 23 static calls, and slots content of all three addresses. To call `STATICCALL`, a temporary auxiliary code in `debug_traceCall` is used. The code of the three contracts remains unchanged.
