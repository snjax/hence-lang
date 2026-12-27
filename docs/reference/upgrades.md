# Upgrades

A contract can let one address replace its code. The next version states how the old storage becomes the new one, and one certificate covers both versions and the step between them.

## Who may upgrade

```ebnf
Upgradeable = "upgradeable" "by" Expression .
```

`upgradeable by WHO` in a contract says which address may replace its code. `WHO` is an expression over the fields:

```hence from=examples/core/upgrade/Savings.hence
contract Savings {
  upgradeable by manager
  entity Member(owner: address) { points: UInt }
  state total: UInt
  state manager: address
  state percent: UInt
  …
}
```

The contract then has the method `upgradeTo(address)`, which only this address can call, and without ether. The [`abi` section](abi.md) can give it another name:

<!-- around: contract Named {
  state manager: address
  constructor() { manager = caller }
  upgradeable by manager
HERE
} -->
```hence part
abi {
  setImplementation(address) = upgrade
}
```

**Whoever may upgrade is trusted with the whole contract.** The method checks only that the new code records itself as the next version. So the manager can install any code, also one that nobody has verified. The report of the first version says this, and its certificate claims nothing about the contract after such a step.

Meaning: [`Upgradeable.Allows`](../../Hence/Core/Spec/Upgrade.lean).

## The next version

```ebnf
Upgrade     = "upgrade" "from" name [ "except" Names ] "{" { Place "=" Expression } "}" .
```

`upgrade from NAME { … }` in the next version has one line for every field of this version. `old.x` is the field `x` of the version before:

```hence from=examples/core/upgrade/SavingsV2.hence
import "Savings.hence"

// Second version. The bonus is finer, members can pass points on, and the
// manager can be replaced. The fields have other names and another order.
contract SavingsV2 {
  upgrade from Savings {
    Member.points = old.Member.points
    supply = old.total
    basisPoints = 100 * old.percent
    admin = old.manager
    successor = zero
  }
  …
}
```

* Every field needs a line, also if its name stays the same.
* A line depends only on the old state, and not on the caller or the time. An upgrade has no `require`.
* A field with a value for each record takes over a whole field with the same types, or starts with `0`. Nothing can run over all records.
* A field that starts with `0` gets a place of its own. The certificate proves that the version before never writes there.
* An `enum` with the same name has to begin with the members that it had before.

The report lists the old fields that no line reads, because the new version does not know their values, and the methods that it no longer has. Nothing clears the storage of such a field.

Meaning: [`Upgrade.state`](../../Hence/Core/Spec/Upgrade.lean) is the new state for an old one.

## A correct upgrade

An upgrade is correct if three things hold for every state that the old invariants allow:

* Every line has a value, so nothing is divided by zero and no subtraction falls below zero.
* The new state satisfies the new invariants.
* Every view that both versions have gives the same answer before and after, or fails both times.

`upgrade from Savings except (bonus)` allows the answer of `bonus` to change.

The engine proves this from the two sources, without looking at the bytecode. If a line is wrong, the build names the line, the invariant or the view that fails.

Meaning: [`Upgrade.Sound`](../../Hence/Core/Spec/Upgrade.lean) has the three conditions.

## Build and deploy

Build the versions one after the other. The second build needs the package of the first one:

<!-- sh: hence examples && cp examples/core/upgrade/Savings*.hence . -->
```sh
hence build Savings.hence out/v1
hence build SavingsV2.hence out/v2 --callee Savings.hence out/v1
```

First check the deployment conditions in the report. The proof uses the **exact original package**. Another build of the same source can put fields in different slots. Check the original creation transaction against the creation code digest, excluding constructor arguments. Compare the deployed runtime with the reported digest, or follow the instructions under `engraved` when the constructor fills parts of the code.

To upgrade, deploy the second package like any other contract. The manager then calls `upgradeTo` on the first contract with the address of the new one. The contract keeps its address, its ether and its storage. The call converts the storage in the same transaction, and it fails as a whole if anything goes wrong. The constructor of the second version runs only for its own deployment and has no part in the upgrade.

**Deploy the second version yourself with the creation code of its package, or check before the upgrade that its account has had this code since an earlier transaction.** Other creation code can install the same bytes and use `SELFDESTRUCT`. If the upgrade is in the same transaction, the account disappears at its end. The upgraded contract then does nothing, and whoever created the account can put other code at its address and take the contract over. A [test](../../scripts/test_core_upgrade.py) shows this on Anvil. The method that upgrades cannot see how the account was created.

In the two safe cases the account keeps its code under the rules of Cancun. The certificate shows that this code cannot remove or replace itself. An account that delegates to the second version ([EIP-7702](https://eips.ethereum.org/EIPS/eip-7702)) has other code, and its owner can change it at any time.

Meaning: none, this is about the deployment.

## What the certificate says

The certificate of the second version covers every history that starts with the creation of the first one, with any code of others before, between and after the calls. It says that

* the first version follows its source until the upgrade, and the second one follows its source afterwards;
* only the address behind `upgradeable by` can upgrade, and only once;
* the storage determines every field of either version, so no value gets lost on the way;
* the gas bound under `upgrade` in the report is enough for the whole upgrade, and `gasAfterUpgrade` of each method, and of `receive()` for a call without data, is enough for a call after it. Such a call goes through the first version, so it needs more than `gas`, which is the bound for a contract that was created with the second package.

As for every contract, nothing is assumed about the code of others but that it cannot change the code and the storage of this account. An upgrade adds one condition about the deployment, which the report lists under `deployment`.

The report also shows an example under `upgrade`: arguments with which the first version can be created, and the account that can then upgrade it. This upgrade was run on the model of the EVM.

A [property](../checking/properties.md) that is proved for `Savings` holds as long as `Savings` runs.

Meaning: [`Version`](../../Hence/Core/Spec/Upgrade.lean) is a contract with its place among the versions. [What you have to trust](../trust.md) has the rest of the theorem.

## Limits

These are refused for now:

* a second version that can be replaced again, so there are at most two versions. A version without `upgradeable by` still has the method, because the upgrade itself runs its code, but every later call of it fails;
* a string in the storage of either version;
* a new field whose first key is longer than an address, such as `uint256`, if the first version stores its hashed fields under addresses or shorter keys;
* a version that calls other contracts or needs a loop, in either place;
* a record that keeps some of its fields for each account and drops others;
* `--library` for a version that replaces another one.

Meaning: none, these are limits of the compiler and the proof.
