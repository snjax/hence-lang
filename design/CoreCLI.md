# Connecting Core to the `hence` command

Status: **Core is the default engine.** The profiles of alpha.3 need `--engine alpha` or their name. The release stream owns this page and [scripts/hence.py](../scripts/hence.py). The checker stream owns [scripts/core.py](../scripts/core.py), whose interface is defined in [untrusted/core_suite.py](../untrusted/core_suite.py).

## Commands

| Command | Effect with Core |
| --- | --- |
| `hence explain SOURCE` | Parses only. Prints every method and every revert condition |
| `hence build SOURCE PACKAGE` | Creates and verifies a package. Prints the gas bounds, the remaining revert conditions, the storage bound and what a reader has to check |
| `hence verify SOURCE PACKAGE` | Rebuilds the claim from the source and the bytes. Hints and reports in the package are not trusted |
| `hence prove PROPERTIES` | Proves the [properties](../docs/core-language.md#properties) in a file from the specification alone, and with `--package` for the bytecode |

`build` accepts two options that change the code but not the claim: `--runs N`, the number of calls expected per deployment, and `--library ADDRESS`, which moves shared mathematics to a second contract. The package then contains that contract as well, and it has to be deployed at this address. The report lists it under `libraries` with its gas and the bounds of its arguments, and `deployment` says what the theorem needs of its account. `verify` needs neither option.

`build` and `verify` also accept `--callee SOURCE PACKAGE` for every contract that the source calls as `certified` or creates. Each of these packages is verified against its source.

`--block-gas-limit N` sets the gas limit of one transaction, 16,777,216 by default. There is no option to skip the gas bound. `--clock N` lets the certificate assume block times below 2^N seconds, with `N` from 32 on. Both are part of the claim. `verify` proves the claim for the values that it is given and does not read them from the package, so whoever relies on a package chooses them.

`build --example JSON` names a creation that succeeds, for a constructor whose arguments the search does not find. `--tactics compiled` lets `verify` use the [compiled tactics](../scripts/core_native.py), which adds a C compiler to the trusted parts. The report records it. Options of other profiles are errors, not ignored.

`--json` prints the report as one line of JSON, the same that `scripts/core.py` prints. The exit code is 3 when the checker rejects a package, 2 for wrong options and 1 for other errors, so a script can tell a failed proof from a broken installation.

## Where the code is

There is one implementation. [scripts/hence.py](../scripts/hence.py) only looks at `--engine` and passes everything else to a program that defines its own options and messages:

| Command | Program |
| --- | --- |
| `build`, `verify` | [scripts/core.py](../scripts/core.py) |
| `explain` | [scripts/core_explain.py](../scripts/core_explain.py), which also prints the reports as text |
| `prove` | [scripts/core_property.py](../scripts/core_property.py) |
| everything with another engine | [scripts/hence_alpha.py](../scripts/hence_alpha.py) |

Called as `hence`, these programs differ in two ways. They print text unless `--json` is given, and they compile the engine when it is missing instead of naming the command for it. `build` also makes the library of [compiled tactics](../scripts/core_native.py). [scripts/test_core_command.py](../scripts/test_core_command.py) compares both ways, and [npm/core.sh](../npm/core.sh) tests the installed archive through `hence` alone.

`explain` does not show the storage layout, because the compiler chooses it during `build`. It is in `hints.json` of the package.

## The choice of the engine

| Command line | Engine |
| --- | --- |
| No `--engine`, or `--engine core` | Core |
| `--engine alpha` | A profile of alpha.3, which the source chooses |
| `--engine NAME` | This profile |
| `certify`, `link`, `upgrade`, `demo` and the other commands that Core does not have | The profiles, without an option |

* Only the command line chooses. No source, package or failed proof starts another engine, because that would replace the requested claim with a different one.
* If Core refuses something that may belong to the alpha, it adds one line that names `--engine alpha`. This happens for a source that it cannot read, an option that it does not know, a folder as the source and a package without `hints.json`. A failed proof gets no such line. The files in a package can select a message but never a weaker check.
* With `--engine core` the line is left out. The two are the same otherwise.

The regressions of the alpha call `scripts/hence_alpha.py` directly and do not depend on this choice. The documented commands of the profiles name their engine. The frozen contracts in [tests/auto](../tests/auto) keep their text, since it is covered by checksums, so their `prove` commands need `--engine alpha` when you run them by hand.

## Output of `explain`

Every entry lists all conditions, in the order they are checked. The example shows one method of [Limits.hence](../examples/auto/Limits.hence).

```text
redeem(address,uint256) returns (bool)
  can revert if
    the calldata does not match the signature
    ether is sent
    it runs inside a static call and has an effect
    line 25: quota(grantor, me) at entry does not cover all debits, here amount
```

The kinds are those of the Core suite: `require`, `debit`, `undefined`, `no-solution`, `result-width`, `abi`, `static-write`, `reentry`, `external-call` and `gas`. The list comes from the specification, so it is available before a build. At that point it can include conditions that never occur, such as a sum that always fits. The certificate lists only the conditions that the proof did not rule out, and says that the bytes revert in no other case. `build` prints that shorter list.

## Open questions

* **Trust options.** Core always uses native evaluation, Z3 and cvc5, and `--trust` is an error. Decide whether it should narrow that set. The report lists what a proof used in either case.
* **`upgrade`.** `hence build NEW PACKAGE --callee OLD OLD_PACKAGE` verifies a migration between two versions, because the new source names the old one. Decide whether the public command gets a word of its own for the old version.
