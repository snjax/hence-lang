# CLI commands

Run `bin/hence` from the source directory. Start with [Allocation](index.md) for local accounting or [Collection](fixed.md) for an external call. Use a new package directory for each build.

## Inspect and build

```sh
src=examples/auto/Allocation.hence
out=.work/Budget
bin/hence explain "$src" --engine auto
bin/hence build "$src" "$out" --engine auto
```

`explain` reports the contract, profile and method names. Check that the result lists `allocate` and `available`. A successful build produces a checked package.

| Auto file | What to inspect |
|---|---|
| `abi.json` | Public methods, arguments, results, errors and events |
| `creation.hex` | Deployment bytecode |
| `runtime.hex` | Bytecode installed by the constructor |
| `plan.json` | Stored and derived fields |
| `AutoProof.lean` | Generated proof |
| `manifest.json` | File hashes for this package |

## Verify a package

```sh
bin/hence verify "$src" "$out" --engine auto
```

Supply the source you reviewed independently. The verifier uses that file to reconstruct the expected claim. A source copy supplied by whoever built the package could describe a different contract.

## Prove a property

```sh
bin/hence prove "$src" --nondecreasing fees --package "$out"
```

This asks whether the fees can decrease across an allowed transition and ties the result to this package. For a model-only check omit `--package "$out"`. For an example with two variables see [swap pricing](pool.md#swaps-at-fixed-supply).

## Change a requirement

Try changing the initial budget to 9,000. Both the constructor and the invariant must change. Keep the original package.

```sh
mkdir -p .work/revision
next=.work/revision/Allocation.hence
sed 's/10000/9000/g' "$src" > "$next"
bin/hence verify "$next" "$out" --engine auto
```

The final command should reject the mismatch. Build a separate package and rerun the additional property.

```sh
out=.work/Budget9000
bin/hence build "$next" "$out" --engine auto
bin/hence verify "$next" "$out" --engine auto
bin/hence prove "$next" --nondecreasing fees --package "$out"
```

Compare the two ABIs before updating your client. A fresh deployment proof does not establish that live balances can migrate to the smaller budget.

## Troubleshooting

- **Output exists**. Use a new path for `build`. Give `verify` the matching path and flags.
- **Unknown method or unsupported transition**. Run `explain` and check your [profile](language.md). The alpha recognizes a subset of integer equations and external calls.
- **Proof failed**. Check the first failing obligation, the input bounds and the exact source. A failed proof alone does not establish that a counterexample exists.
- **Native evaluation or solver required**. Review the [trust modes](verification.md#trust-modes) before enabling one. Use `bin/hence --help` for the installed options.
