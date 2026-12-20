# CLI commands

After [installing Hence](index.md#install-hence), run `hence examples` once in an empty directory. It creates `examples/` and refuses to overwrite an existing directory. All paths are relative to your working directory. Start with [Allocation](index.md) for local accounting or [Collection](fixed.md) for an external call. Use a new package directory for each build.

## Inspect and build

```sh
src=examples/auto/Allocation.hence
out=.work/Budget
hence explain "$src" --engine auto
hence build "$src" "$out" --engine auto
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
hence verify "$src" "$out" --engine auto
```

Supply the source you reviewed independently. The verifier uses that file to reconstruct the expected claim. A source copy supplied by whoever built the package could describe a different contract.

## Prove a property

The first command checks the specification alone. The second connects the same claim to the verified build.

```sh
hence prove "$src" --nondecreasing fees
hence prove "$src" --nondecreasing fees --package "$out"
```

Both ask whether fees can decrease across an allowed transition. For an example with two variables see [swap pricing](pool.md#swaps-at-fixed-supply).

To check a theorem about any finite sequence of swaps, run the bundled [no-arbitrage example](no-arbitrage.md). This checks the supplied Lean proof against the Stable model alone.

```sh
hence demo arbitrage
```

## Change a requirement

Try changing the initial budget to 9,000. Both the constructor and the invariant must change. Keep the original package.

```sh
mkdir -p .work/revision
next=.work/revision/Allocation.hence
sed 's/10000/9000/g' "$src" > "$next"
hence verify "$next" "$out" --engine auto
```

The final command should reject the mismatch. Build a separate package and rerun the additional property.

```sh
out=.work/Budget9000
hence build "$next" "$out" --engine auto
hence verify "$next" "$out" --engine auto
hence prove "$next" --nondecreasing fees --package "$out"
```

Compare the two ABIs before updating your client. A fresh deployment proof does not establish that live balances can migrate to the smaller budget.

## Solver modes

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

- **Missing Lake**. Install Elan and make sure `lake` is on your PATH. The packaged CLI selects Lean 4.35.0 even inside a different Lean project.
- **Disk usage**. The default engine cache is `~/.cache/hence/`. Set `XDG_CACHE_HOME` to an absolute directory to relocate it. Each engine revision has a separate directory. You can remove unused versions while Hence is stopped.
- **Output exists**. Use a new path for `build`. Give `verify` the matching path and flags.
- **Unknown method or unsupported transition**. Run `explain` and check your [profile](language.md). The alpha recognizes a subset of integer equations and external calls.
- **Proof failed**. Check the first failing obligation, the input bounds and the exact source. A failed proof alone does not establish that a counterexample exists.
- **Native evaluation or solver required**. Review the [trust modes](verification.md#trust-modes) before enabling one. Use `hence --help` for the installed options.
