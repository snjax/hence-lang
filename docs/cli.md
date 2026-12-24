# CLI commands

After [installing Hence](index.md#install-hence), run `hence examples` once in an empty directory. It creates `examples/` and refuses to overwrite an existing directory. All paths are relative to your working directory. Use a new package directory for each build.

```sh
src=examples/core/Lender.hence
hence explain "$src"
hence build "$src" .work/Lender
hence verify "$src" .work/Lender
hence prove examples/core/properties/ShareLedger.hence
```

| Command | What it prints |
|---|---|
| `explain` | Every method and what can make it revert, before anything is compiled |
| `build` | The gas bound of each method, the reasons to revert that the proof has not excluded, and what you still have to check yourself |
| `verify` | The same for a package that you received. Nothing in the package is trusted |
| `prove` | The [properties](core-language.md#properties) in a file. Add `--package DIR` to state them for the bytecode |

The first command compiles the engine, and the first `build` also its tactics. Together this takes several minutes, once for each version of Hence. The exit code is 0 for a verified package or a proved file, 3 for a rejection, 2 for wrong options and 1 for any other error. `--json` prints one line for scripts.

## Build a package

`build` writes the bytecode to `creation.hex` and `runtime.hex`, the interface to `abi.json`, a copy of the source, and the hints from which `verify` finds the proof again. If the proof fails, it stores nothing. It never overwrites a package. `hence build --help` lists the options.

| Option | Effect |
|---|---|
| `--runs N` | The number of calls that you expect for each deployment. Few give short code, many give cheap calls |
| `--library ADDRESS` | Moves shared mathematics to a second contract at this address |
| `--callee SOURCE PACKAGE` | The package of a contract that the source calls as `certified` or creates |
| `--clock N` | Assumes block times below 2^N seconds, and the certificate says so |
| `--block-gas-limit N` | The gas limit of one transaction, 16,777,216 by default. Every method has to fit |

`verify` takes the last three as well, because they are a part of what is proved. Give the same callees as for `build`, and choose the limits that you rely on.

## Verify a package

Supply the source that you reviewed yourself. The verifier reads the expected behavior from that file alone. The copy in the package could describe a different contract, and even a changed space makes `verify` refuse it.

## Change a requirement

Try changing the initial budget to 9,000. Both the constructor and the invariant must change. Keep the original package.

```sh
src=examples/auto/Allocation.hence
hence build "$src" .work/Budget
mkdir -p .work/revision
next=.work/revision/Allocation.hence
sed 's/10000/9000/g' "$src" > "$next"
hence verify "$next" .work/Budget
```

The final command refuses the package, since it was built from a different source. Build a new one, and compare the two interfaces before you update your client.

```sh
hence build "$next" .work/Budget9000
hence verify "$next" .work/Budget9000
```

A proof about a new deployment does not say that live balances can move to the smaller budget. For that, see [upgrades](core-language.md#upgrades).

## Profiles of the alpha

Everything above uses Core, the one engine of the beta. The profiles of alpha.3 are still installed for the sources and packages that were made for them. Name them:

| Option | Which profile |
|---|---|
| `--engine alpha` | The source chooses it, as `hence` did in alpha.3 |
| `--engine auto`, `--engine fixed` and [others](../scripts/hence.md) | This one. `hence --engine alpha --help` lists them |

No engine takes over what another one refused. If Core cannot read a source, does not know an option or finds a package of the alpha, it says so and names the option. A package of one engine never verifies with another. The commands `certify`, `link`, `upgrade` and `demo` exist only for the profiles and need no option.

About half of the older examples are valid sources for both engines. The result differs, also in the storage layout. See [Moving to the beta](beta.md).

### Inspect and build with Auto

```sh
src=examples/auto/Allocation.hence
out=.work/Budget
hence explain "$src" --engine auto
hence build "$src" "$out" --engine auto
```

`explain` reports the contract, profile and method names. Check that the result lists `allocate` and `available`. A successful build produces a checked package. The proposed layout in `explain` may change during optimization. Inspect the files from the actual build.

| Auto file | What to inspect |
|---|---|
| `abi.json` | Public methods, arguments, results, errors and events |
| `creation.hex` | Deployment bytecode |
| `runtime.hex` | Bytecode installed by the constructor |
| `plan.json` | Stored and derived fields |
| `AutoProof.lean` | Generated proof |
| `manifest.json` | File hashes for this package |

### Verify an Auto package

```sh
hence verify "$src" "$out" --engine auto
```

Supply the source you reviewed independently. The verifier uses that file to reconstruct the expected claim. A source copy supplied by whoever built the package could describe a different contract.

For a local Auto package, add `--qualify` to both `build` and `verify` to require [gas bounds and successful examples](verification.md#gas-and-reachability). To replay specific paths, save the `witness` object from the `Entry coverage` line and pass `--paths paths.json` to `verify`.

### Prove a property of the model

The first command checks the specification alone. The second connects the same claim to the verified build.

```sh
hence prove "$src" --engine alpha --nondecreasing fees --out .work/Fees.lean
hence prove "$src" --engine alpha --nondecreasing fees --out .work/Fees.lean --check --package "$out"
```

The property requires fees to stay constant or increase across each allowed transition. With `--check`, the verifier compares the saved file to a proof it reconstructs locally and runs its own copy. For an example with two variables see [swap pricing](pool.md#swaps-at-fixed-supply).

To check a theorem about any finite sequence of swaps, run the bundled [no-arbitrage example](no-arbitrage.md). This checks the supplied Lean proof against the Stable model alone.

```sh
hence demo arbitrage
```

### Check an indexed token

[Token.hence](../examples/fixed/Token.hence) uses the [account book](fixed.md#building-the-token-from-a-specification) by default. Select Auto to give each spender a permanent ID on the first positive approval. The verifier proves that distinct owner and spender pairs have distinct slots. The registry holds up to `2^95 − 2` spenders. Clearing an approval keeps the ID.

```sh
token=examples/fixed/Token.hence
hence prove "$token" --engine alpha --constant supply --out .work/Supply.lean
hence build "$token" .work/Indexed --engine auto --qualify
hence verify "$token" .work/Indexed --engine auto --qualify
hence prove "$token" --engine alpha --constant supply --out .work/Supply.lean --check --package .work/Indexed
```

The first command checks the model alone. The last checks that supply stays constant over any finite sequence of direct calls from a valid indexed state, including failed calls. Successful deployment establishes the initial state. If every ID is taken, a positive approval for a new spender may revert. Existing allowances still work. See [indexed storage](conformance.md#indexed-storage).

### Choose another engine

Use `hence explain SOURCE --engine alpha` to see which profile the source selects. Some profiles require an explicit engine. Keep the same engine and trust policy when verifying the package.

* For a Lean contract that calls a token, try [Collection](fixed.md#build-the-example) with `--engine fixed --trust native`.
* For a single-file pool with a `deploy` block, use [the pool engine](../scripts/hence.md#single-file-pool-projects). The [Stable example](no-arbitrage.md#run-the-proof) supports `prove --no-round-trip` with or without a package.
* For the exchange, factory or linked three-asset pool, use the [multi-file commands](../scripts/hence.md#multi-file-protocols). Check the [scope of each certificate](verification.md#linked-contracts).

### Solver modes

Both solvers ship in the npm package. Use `--smt z3` or `--smt cvc5` for optimization hints in Auto. To allow a solver to discharge proof obligations, explicitly opt in on both commands.

```sh
src=examples/auto/Matching.hence
out=.work/Matching
hence build "$src" "$out" --engine auto --trust z3
hence verify "$src" "$out" --engine auto --trust z3
cat "$out/trust.json"
```

Repeat with a fresh output path and `--trust cvc5` to compare the reports. See [trust modes](verification.md#trust-modes) for the additional assumptions.

## Troubleshooting

See [Troubleshooting](troubleshooting.md) for complete messages and their fixes.

- **Missing Lake**. Install Elan and make sure `lake` is on your PATH. The packaged CLI selects Lean 4.35.0 even inside a different Lean project.
- **Disk usage**. The default engine cache is `~/.cache/hence/`. Set `XDG_CACHE_HOME` to an absolute directory to relocate it. Each engine revision has a separate directory. You can remove unused versions while Hence is stopped.
- **Output exists**. Use a new path for `build`. Give `verify` the matching path and flags.
- **`What was made for alpha.3 needs --engine alpha`**. Core could not read the source, the option or the package. See [profiles of the alpha](#profiles-of-the-alpha).
- **Rejected**. The report names the open condition with its method and line. A failed proof alone does not show that a counterexample exists.
- **Unknown method or unsupported transition**, in a profile of the alpha. Run `explain` and check your [profile](language.md). It recognizes a subset of integer equations and external calls.
- **Native evaluation or solver required**, in a profile of the alpha. Review the [trust modes](verification.md#trust-modes) before enabling one.
