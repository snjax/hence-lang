# Commands

| Command | What it does |
| --- | --- |
| [`hence examples`](#examples) | Copies the example contracts into `./examples` |
| [`hence explain SOURCE`](#explain) | Lists every method and what can make it revert, before anything is compiled |
| [`hence build SOURCE PACKAGE`](#build-a-package) | Compiles the contract, proves the theorem about its bytecode, and stores both in a new folder |
| [`hence verify SOURCE PACKAGE`](#verify-a-package) | Checks a package that you received against your own source |
| [`hence prove PROPERTIES`](#prove) | Proves the [properties](checking/properties.md) in a file |
| [`hence theorem PROJECT`](#theorems) | Checks [theorems about whole histories](checking/theorems.md) of a contract, such as "nobody can gain by trading" |
| [`hence import INPUT WORK`](existing-code.md) | Writes a draft of a specification for a contract that Solidity or Vyper has compiled, and compares both |
| `hence --version` | Prints the version |
| `hence COMMAND --help` | Prints the options of a command |

After [installing Hence](index.md#install-hence), try all of them in an empty folder:

```sh
hence examples
src=examples/core/Lender.hence
hence explain "$src"
hence build "$src" .work/Lender
hence verify "$src" .work/Lender
hence prove examples/core/properties/ShareLedger.hence
```

All paths are relative to the folder in which you run the command. The first command that needs Lean compiles the engine, and the first `build` also its tactics. Together this took over 4 minutes here with 16 threads and about 8 with four, once for each version of Hence.

Every message of the commands stands in [Messages](messages.md).

## Examples

`hence examples` creates the folder `examples/`. It takes no options and never overwrites a folder.

## Explain

`hence explain SOURCE` reads the source and proves nothing, so it answers at once. It prints each method with the reasons for which a call can revert, in the words of the source. A reason in this list can be impossible. The report of a package leaves out those that a proof excludes.

| Option | Effect |
| --- | --- |
| `--json` | Prints one line of [JSON](#reports-for-scripts) |

## Build a package

`hence build SOURCE PACKAGE` writes a [folder](#the-files-of-a-package) with the bytecode, the interface and the proof data. The folder must not exist. If the proof fails, nothing is stored.

The report lists the most gas that each method needs, the reasons to revert that the proof has not excluded, and what you still have to check yourself.

| Option | Effect |
| --- | --- |
| `--runs N` | The number of calls that you expect for each deployment. A small number gives short code, and a large one cheap calls. A contract of more than 1,000 instructions can get shorter code by it if fields stand in the code, and the report says when this is worth a try. |
| `--apart` | Gives each field a storage slot of its own. By default small fields can share a slot, and if a proof stays open that way, `build` starts again with a slot for each field. If that does not help, it does the same with the fields that only the constructor writes, which otherwise stand in the code. For a long contract of which you know this already, the option saves the first attempt. It holds for this contract and not for those that it creates |
| `--no-estimates` | Start directly with the general root search for higher-degree constraints. This can simplify a proof. The exact inequalities still decide the result. |
| `--library ADDRESS` | Moves shared mathematics to a second contract at this address. The folder `library` in the package holds its code |
| `--example JSON` | A creation that succeeds, if the search finds none, such as `{"arguments": [1, 2], "value": 0, "sender": 5, "time": 1800000000}`. See [State](reference/state.md#a-contract-that-can-exist) |
| `--callee SOURCE PACKAGE` | The package of another contract. You need it once for each contract that the source calls as `certified` or replaces, and for those that these need in turn. For a contract that the source creates it is optional, because `build` makes that package itself |
| `--clock N` | Assumes block times below 2^N seconds, with N from 32 to 256. The report says so. It helps where a method computes with the time, and makes such code shorter |
| `--block-gas-limit N` | The gas limit of one transaction, from 21,000 to 2^32. The default is 16,777,216. Every method has to fit, together with 40 gas for each byte of its longest arguments. Only a method without a gas bound does not, see [what the certificate says](trust.md) |
| `--first` | Ends at the first open condition |
| `--show-proof` | Also prints what was open in the proof, in the words of Lean, where an example shows what is wrong. Without an example these lines are always there. [Troubleshooting](troubleshooting.md#a-condition-of-the-proof-is-open) says how to read them |
| `--jobs N` | Proves up to N paths of a method at the same time, from 1 to 64. The default is 6, and up to 14 on a machine with 16 or more threads and 12 GB of free memory. It changes the time and not the result |
| `--memory GB` | How much memory Lean may use for a proof, from 3 on. The default is what is free on the machine or in its container, but at least three quarters of the whole. At this limit the command says so and names what is open. Nothing is decided then about the parts that it had not finished |
| `--tactics interpreted` | Runs the proofs without the machine code that the first build makes. This is several times slower. The default is `compiled` |
| `--json` | Prints the report as one line of [JSON](#reports-for-scripts) |

## Verify a package

`hence verify SOURCE PACKAGE` proves everything again and trusts nothing in the package. Supply the source that you reviewed yourself, since the command reads the expected behavior from that file alone. The copy in the package could describe another contract. Even a changed space makes `verify` refuse the package.

It takes the options of `build`, except `--runs`, `--apart`, `--no-estimates`, `--library` and `--example`, which the package keeps. `--callee`, `--clock` and `--block-gas-limit` are a part of what is proved. Give the same callees as for `build`. The code can rely on `--clock`, so give a package that was built with it the same number or a lower one. Choose the limits that you rely on.

A script that has to be sure asks for both, exit code 0 and `"status": "verified"` in the output of `--json`:

<!-- sh: cp examples/auto/Allocation.hence contract.hence && hence build contract.hence package -->
```sh
report=$(hence verify contract.hence package --json) &&
  printf '%s\n' "$report" | grep -q '"status": "verified"'
```

### Change a requirement

A package belongs to one source. Change the initial budget of an example from 10,000 to 9,000, and the old package is refused:

```sh exit=3
src=examples/auto/Allocation.hence
hence build "$src" .work/Budget
mkdir -p .work/revision
next=.work/revision/Allocation.hence
sed 's/10000/9000/g' "$src" > "$next"
hence verify "$next" .work/Budget
```

Build a new one, and compare the two interfaces before you update your client:

```sh
hence build "$next" .work/Budget9000
hence verify "$next" .work/Budget9000
```

A proof about a new deployment does not say that live balances can move to the smaller budget. For that, see [upgrades](reference/upgrades.md).

## Prove

`hence prove PROPERTIES` takes a file that imports a contract and states [properties](checking/properties.md) of it. Without options the proof is about the source. With `--package` it is also about the bytecode: the command verifies the package again and joins both results in one theorem.

| Option | Effect |
| --- | --- |
| `--package PACKAGE` | States the properties for this package of the contract |
| `--clock N` | As the package was built. It belongs to `--package` |
| `--block-gas-limit N` | As the package was built |
| `--memory GB` | As for `build` |
| `--tactics interpreted` | As for `build` |
| `--json` | Prints a list in [JSON](#reports-for-scripts) with one entry for each property |

## Theorems

`hence theorem PROJECT` takes a folder, or files of Lean, and checks each theorem about a specification in it. The report calls a theorem proved, proved only under conditions, false with the calls that break it, or open. It needs no package, and `build` and `verify` never ask for theorems. See [Theorems about a contract](checking/theorems.md).

| Option | Effect |
| --- | --- |
| `--package PACKAGE` | States the theorems for this package too. You can give it several times |
| `--accept NAME` | Takes the conditions under which this theorem is proved. The report repeats them |
| `--search SECONDS` | How long to look for a counterexample to each theorem without a proof. The default is 20, and 0 turns the search off |
| `--minutes N` | How long the whole run may take. The default is 10. The report names what was not done by then, and the next run goes on from there |
| `--jobs N` | How many files to compile, and how many searches to run, at the same time |
| `--clock N`, `--block-gas-limit N` | As the package was built |
| `--memory GB`, `--tactics interpreted` | As for `build` |
| `--json` | Prints the report for scripts |

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | The package is verified, or every property or theorem is proved. For `explain` and `examples`: done |
| 1 | An error that decides nothing, such as too little memory, or a package folder that exists already |
| 2 | A mistake in the command, also a path that does not exist |
| 3 | The source, the package or a property is refused, or a theorem is false or open. The report says why |
| 4 | Only for `theorem`: some theorems are proved only under conditions, and nothing is worse |
| 130 | You stopped the command |

A signal other than Ctrl-C gives 128 and the number of the signal.

## The files of a package

| File | Holds |
| --- | --- |
| `creation.hex` | The creation code. Send it with the arguments of the constructor behind it |
| `runtime.hex` | The code that then stands at the address, except for [fields in the code](#fields-in-the-code) |
| `abi.json` | The interface for wallets and libraries |
| `source.hence` | A copy of the source, with all imported files in one text |
| `hints.json` | What `verify` needs to find the proof again. Nothing in it is trusted |
| `ir.json` | For work on the compiler. `verify` does not read it |
| `created/` | The packages of the contracts that this one creates, if there are any |
| `library/` | The package of the library, if you built with `--library` |

[After Verified](after-verified.md) shows how to deploy a package, test it and check what stands on the chain.

### Fields in the code

A field that only the constructor sets can stand in the code, see [State](reference/state.md#constructor). In these places `runtime.hex` has zeros, or it ends before them, because the values are known only when the contract is created.

**So the code at the address is not `runtime.hex`, and its hash is not `runtimeSha256`.** The report of `build` and `verify` lists each place under "Fields that the constructor writes into the code", and with `--json` under `engraved`. To compare a deployed contract with its package, read the values from these places and compare all other bytes with the file. This does not replace the check of the creation: [equal runtime code is not enough](trust.md).

## Reports for scripts

With `--json` a report goes to the standard output, and the progress to the standard error. New versions can add fields. The field `schema` changes if the meaning of a field does.

### A verified package

`build` and `verify` print one object:

| Field | Holds |
| --- | --- |
| `schema` | `hence.core.report.v1` |
| `status` | `verified` |
| `theorem` | The name of the theorem in Lean |
| `sourceSha256`, `creationSha256`, `runtimeSha256` | The hashes of the source with its imports, and of both codes |
| `blockGasLimit`, `clock` | The limits of the theorem. `clock` is null without `--clock`. With callees or two versions it is the lowest one |
| `constructor`, `methods` | For each method `signature`, `gas`, `calls`, `reverts` and `example`. `gas` covers the code of the contract itself. What its `calls` to others use comes on top, and so does the price of the transaction |
| `uncalled` | A sentence about the methods for which no successful call was found, or null |
| `example`, `creations` | A creation that succeeds, and which creations the theorem covers |
| `idle`, `idleAfterUpgrade` | The most gas of a call that no method answers, or null if `receive any()` answers every call |
| `storage` | The bound for the probability that two entries of the storage share a slot. `shared` lists the fields that the compiler has put into one slot. `apart` is there only if a proof stays open where fields share a slot: it lists these methods, and each field has a slot of its own. `parted` then has the same `methods`, and in `fields` the fields that would have shared a slot. Its `questions` is there only if the attempt ended because one path asked so many hard questions, those that go to Z3 and cvc5 side by side. `stored` says the same about the fields that only the constructor writes: with these `fields` in the code a proof stays open, so they have slots. `long` is there only if the code would be too long for the chain otherwise: its `fields` could stand in the code and have slots, and with `apart` no fields share a slot. `hints.json` keeps `parted`, `stored` and `long` too. `asked` is there only after a build with `--apart`. The report of `verify` has none of the five. `closer` is only a hint of `build`: `limits` has the lines of limits such as `<= 2^128`, whose last value needs one bit more, and `slots` the fields that would then fit one slot, with `<` in place of `<=`. It is there only if calls get cheaper by it |
| `computed` | Fields without a slot, whose value an invariant gives: an equation, or a `sum` whose total nothing else reads |
| `ether` | Only if a source has an invariant about `self.balance`: the contract, the line and the invariant |
| `engraved` | Fields that the constructor writes into the code, there only if a contract has one: each `field` with the byte where it begins, `start`, and its `length`. The code on the chain has the values in these places, so its hash is not `runtimeSha256`. `untried` names the fields for which `--runs` may find shorter code |
| `unobserved` | Fields that the contract stores although no result, event, condition or call depends on them, each with the lines of the invariants that mention it. Only a hint: such a field costs gas, but it can be there for its invariant, as a total that guards a sum. The build doesn't see the statements of a project, so a field that only a statement mentions is listed too. If it is the total of a `sum` and has its slot only because of the limit of its type, `limit` is the line of a write that has to revert there, and otherwise `null`: as a `UInt` it would need no slot. That a method refuses at the limit of the type does not count, and neither does reading the storage from outside. A contract with upgrades has none, because its next version may read the field |
| `callees`, `libraries` | The other contracts of the proof with their hashes |
| `deployment` | What you have to check about the deployed contracts |
| `premises` | What is assumed about answers of other contracts |
| `histories` | Which behavior of other contracts the theorem covers |
| `moments` | Fields that never hold a time later than the block |
| `upgradeable`, `upgrade` | Who can replace the code, and what an upgrade changes |
| `readings` | How conditions with fewer parentheses than their meaning [were read](reference/expressions.md#order-of-operators). It is a help for you, and no proof depends on it |
| `unseen` | Calls of methods whose interface declares no result. If one of them answers `false`, the contract does not notice |
| `axioms`, `native`, `solvers` | What the theorem rests on beyond the kernel of Lean. See [Trust](trust.md) |
| `tactics` | `compiled` or `interpreted` |

Each entry of `reverts` has a `condition` in the words of the source, its `line`, and a `kind`:

| Kind | The call reverts because |
| --- | --- |
| `abi` | The call data does not fit the signature, or ether comes to a method that takes none |
| `require` | A `require` or a `where` fails |
| `undefined` | A difference is below zero, or a divisor is zero |
| `no-solution` | No number satisfies the condition of a `?` |
| `result-width` | A result or a new value does not fit its type |
| `debit` | A record has less than is taken from it |
| `external-call` | A call to another contract, a payment or a creation fails |
| `reentry` | The method is closed while the contract calls another one |
| `static-write` | A static call reaches a method that has an effect |

With `"undecided": true` the proof has not excluded the reason, so it may be impossible. With `"backwards": true` it needs a block time before that of an earlier call.

### A refusal

| Field | Holds |
| --- | --- |
| `schema` | `hence.core.rejection.v1` |
| `status` | `rejected` |
| `reason` | One of the [reasons](messages.md) |
| `open` | A list with `method`, `line`, `path`, `goal` and `assumptions` for each open condition. `goal` is the message |

### An explained source

| Field | Holds |
| --- | --- |
| `schema` | `hence.core.explain.v1` |
| `contract` | The name of the contract |
| `methods` | For each method `signature`, `view`, `payable`, `outputs` and `reverts` |

### Proved properties

`prove` prints a list. Each entry has these fields:

| Field | Holds |
| --- | --- |
| `name`, `contract` | The property and the contract |
| `status` | `proved` or `open` |
| `claims` | The conditions with their lines |
| `open` | What is not proved, with an example if there is one |
| `assumptions` | What is assumed about answers of other contracts |
| `package` | The hashes and the limits of the package, if you gave one |
| `limits` | What the theorem does not cover without a package |
| `native`, `solvers`, `tactics` | As for a package |

## Environment variables

| Variable | Effect |
| --- | --- |
| `PATH` | Has to contain `lake`, which [Elan](https://lean-lang.org/install/) installs. The command chooses the right version of Lean by itself |
| `XDG_CACHE_HOME` | The absolute path of a folder. The compiled engine lies in `hence/` below it. The default is `~/.cache` |
| `LEAN_NUM_THREADS` | How many threads Lean uses. The default is all of them |
| `HENCE_SOLVER_PYTHON` | Only in a checkout: the Python that has Z3 and cvc5. The installed command brings its own |

Each version of the engine has a folder of its own in the cache. For this version it took 750 MB, the installed package 42 MB, and Lean 4.35.0 itself 3 GB. What `hence theorem` has compiled of your files lies there too, in `theorems/`. You can remove the folders of old versions while Hence is stopped.
