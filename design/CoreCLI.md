# Connecting Core to the `hence` command

Status: **plan**. Nothing here is implemented in [scripts/hence.py](../scripts/hence.py). The release stream owns this page and the wiring. The checker stream owns `scripts/core.py`, whose interface is defined in [untrusted/core_suite.py](../untrusted/core_suite.py).

## Commands

| Command | Effect with Core |
| --- | --- |
| `hence explain SOURCE --engine core` | Parses only. Prints the interface, the storage layout and every revert condition |
| `hence build SOURCE PACKAGE --engine core` | Creates and verifies a package. Prints the gas bounds and the storage bound |
| `hence verify SOURCE PACKAGE --engine core` | Rebuilds the claim from the source and the bytes. Hints and reports in the package are not trusted |
| `hence prove PROPERTIES --engine core` | Proves the [properties](../docs/core-language.md#properties) in a file from the specification alone, through `scripts/core_property.py` |

`build` accepts two options that change the code but not the claim: `--runs N`, the number of calls expected per deployment, and `--library ADDRESS`, which moves shared mathematics to a second contract. The package then contains that contract as well, and it has to be deployed at this address. The report lists it under `libraries` with its gas and the bounds of its arguments, and `deployment` says what the theorem needs of its account. `verify` needs neither option.

`build` and `verify` also accept `--callee SOURCE PACKAGE` for every contract that the source calls as `certified` or creates. Each of these packages is verified against its source.

`--block-gas-limit N` sets the gas limit of one transaction, 16,777,216 by default. There is no option to skip the gas bound. `--clock N` lets the certificate assume block times below 2^N seconds, with `N` from 32 on. Both are part of the claim. `verify` proves the claim for the values that it is given and does not read them from the package, so whoever relies on a package chooses them.

`build --example JSON` names a creation that succeeds, for a constructor whose arguments the search does not find. `--tactics compiled` lets `verify` use the [compiled tactics](../scripts/core_native.py), which adds a C compiler to the trusted parts. The report records it. Options of other profiles are errors, not ignored.

`hence` keeps exit code 1 for errors and passes on code 3 when the checker rejects a package, so a script can tell a failed proof from a broken installation.

## Where the code goes

1. Add `core` to `ENGINES`, `--block-gas-limit`, `--clock`, `--callee` and `--tactics` to `build` and `verify`, and `--runs`, `--library` and `--example` to `build`.
2. In `main`, reject every option Core does not define. One allowlist is enough, because the list of legacy options is closed.
3. In `perform`, dispatch to `core.py` before `discover`. The source is already copied to a private file at that point, so parsing and proving read the same bytes.
4. Render the revert table in one function used by both `explain` and `build`.

## Routing without `--engine`

| Stage | Rule |
| --- | --- |
| Until the `token` milestone passes | Core only with `--engine core`. All current defaults stay |
| After it | A source that Core accepts goes to Core. Another source goes to its legacy profile, and the command prints which one and why Core declined |
| Release | The same rule. Legacy profiles need an explicit `--engine` when Core also accepts the source |

* The choice depends on the source alone, before any proof starts. A failed Core proof is an error. `hence` never retries with a legacy profile, because that would replace the requested claim with a weaker one.
* `verify` without `--engine` on a package made by another profile stops and names the option to use. The files in a package can select an error message but never a weaker check.
* The switch changes the meaning of `hence build Token.hence`. The installation tests, the examples in the documentation and [npm/test.sh](../npm/test.sh) need an explicit `--engine` in the same commit.

## Output of `explain`

Every entry lists all conditions, in the order they are checked. The example shows the intended format for one method of [Limits.hence](../examples/auto/Limits.hence).

```text
redeem(address,uint256) -> bool
  Writes   quota(grantor, msg.sender)
  Reverts
    abi           value sent, short calldata or an address above 160 bits
    static-write  called through STATICCALL
    debit         quota(grantor, msg.sender) < amount            line 25
    gas           less than the proved bound, printed by build
```

The kinds are those of the Core suite: `require`, `debit`, `undefined`, `no-solution`, `result-width`, `abi`, `static-write`, `reentry`, `external-call` and `gas`. The list comes from the specification, so it is available before a build. At that point it can include conditions that never occur, such as a sum that always fits. The certificate lists only the conditions that the proof did not rule out, and says that the bytes revert in no other case. `build` prints that shorter list.

## Open questions

* **Trust options.** Core may use native evaluation and both solvers by default. Decide whether `--trust` narrows that set or disappears. The report lists what a proof used in either case.
* **Properties of a package.** `core_property.py --package PACKAGE` states the properties for the bytecode. Decide whether this belongs to `prove`, which speaks about the specification, or to `verify`.
* **`upgrade`.** `core.py build NEW PACKAGE --callee OLD OLD_PACKAGE` verifies a migration between two versions, because the new source names the old one. Decide whether the public command gets a word of its own for the old version.
