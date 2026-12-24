# Connecting Core to the `hence` command

Status: **works with `--engine core`**. Without `--engine`, `hence` still chooses an alpha profile. The release stream owns this page and the dispatch in [scripts/hence.py](../scripts/hence.py). The checker stream owns [scripts/core.py](../scripts/core.py), whose interface is defined in [untrusted/core_suite.py](../untrusted/core_suite.py).

## Commands

| Command | Effect with Core |
| --- | --- |
| `hence explain SOURCE --engine core` | Parses only. Prints every method and every revert condition |
| `hence build SOURCE PACKAGE --engine core` | Creates and verifies a package. Prints the gas bounds, the remaining revert conditions, the storage bound and what a reader has to check |
| `hence verify SOURCE PACKAGE --engine core` | Rebuilds the claim from the source and the bytes. Hints and reports in the package are not trusted |
| `hence prove PROPERTIES --engine core` | Proves the [properties](../docs/core-language.md#properties) in a file from the specification alone, and with `--package` for the bytecode |

`build` accepts two options that change the code but not the claim: `--runs N`, the number of calls expected per deployment, and `--library ADDRESS`, which moves shared mathematics to a second contract. The package then contains that contract as well, and it has to be deployed at this address. The report lists it under `libraries` with its gas and the bounds of its arguments, and `deployment` says what the theorem needs of its account. `verify` needs neither option.

`build` and `verify` also accept `--callee SOURCE PACKAGE` for every contract that the source calls as `certified` or creates. Each of these packages is verified against its source.

`--block-gas-limit N` sets the gas limit of one transaction, 16,777,216 by default. There is no option to skip the gas bound. `--clock N` lets the certificate assume block times below 2^N seconds, with `N` from 32 on. Both are part of the claim. `verify` proves the claim for the values that it is given and does not read them from the package, so whoever relies on a package chooses them.

`build --example JSON` names a creation that succeeds, for a constructor whose arguments the search does not find. `--tactics compiled` lets `verify` use the [compiled tactics](../scripts/core_native.py), which adds a C compiler to the trusted parts. The report records it. Options of other profiles are errors, not ignored.

`--json` prints the report as one line of JSON, the same that `scripts/core.py` prints. The exit code is 3 when the checker rejects a package, 2 for wrong options and 1 for other errors, so a script can tell a failed proof from a broken installation.

## Where the code is

There is one implementation. `core_engine` in [scripts/hence.py](../scripts/hence.py) looks for `--engine core` and passes everything else to a program that defines its own options and messages:

| Command | Program |
| --- | --- |
| `build`, `verify` | [scripts/core.py](../scripts/core.py) |
| `explain` | [scripts/core_explain.py](../scripts/core_explain.py), which also prints the reports as text |
| `prove` | [scripts/core_property.py](../scripts/core_property.py) |

Called as `hence`, these programs differ in two ways. They print text unless `--json` is given, and they compile the engine when it is missing instead of naming the command for it. `build` also makes the library of [compiled tactics](../scripts/core_native.py). [scripts/test_core_command.py](../scripts/test_core_command.py) compares both ways, and [npm/core.sh](../npm/core.sh) tests the installed archive through `hence` alone.

`explain` does not show the storage layout, because the compiler chooses it during `build`. It is in `hints.json` of the package.

## Routing without `--engine`

Today Core runs only with `--engine core`, and all other defaults stay. The plan is that a source which Core accepts goes to Core, and another one to its legacy profile, with a line that says which one and why Core declined. Legacy profiles then need an explicit `--engine` when Core also accepts the source.

This switch is **not made yet**, and it needs a decision before the release. Core parses 74 of the 150 older examples in `examples/`, so their builds would change without a word in the command. Many tests and guides call `hence` without `--engine` and rely on today's choice.

* The choice depends on the source alone, before any proof starts. A failed Core proof is an error. `hence` never retries with a legacy profile, because that would replace the requested claim with a weaker one.
* `verify` without `--engine` on a package of Core already stops and names the option to use. The files in a package can select an error message but never a weaker check.
* The switch changes the meaning of `hence build Token.hence`. The installation tests, the examples in the documentation and [npm/test.sh](../npm/test.sh) need an explicit `--engine` in the same commit.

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
