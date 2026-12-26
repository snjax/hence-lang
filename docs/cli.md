# CLI commands

After [installing Hence](index.md#install-hence), run `hence examples` once in an empty directory. It creates `examples/` and refuses to overwrite an existing directory. All paths are relative to your working directory. Use a new package directory for each build.

<!-- sh: hence examples -->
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

The first command compiles the engine, and the first `build` also its tactics. Together this took over 4 minutes here with 16 threads and about 8 with four, once for each version of Hence. The exit code is 0 for a verified package or a proved file, 3 for a rejection, 2 for a mistake in the command, 130 if you stopped it and 1 for any other error. With `--json`, `build` and `verify` print one line for scripts, and `prove` a list with one entry for each property.

## Build a package

`build` writes the bytecode to `creation.hex` and `runtime.hex`, the interface to `abi.json`, a copy of the source, and in `hints.json` what `verify` needs to find the proof again. `ir.json` is for work on the compiler, and `verify` does not read it. If the proof fails, it stores nothing. It never overwrites a package. `hence build --help` lists the options.

| Option | Effect |
|---|---|
| `--runs N` | The number of calls that you expect for each deployment. Few give short code, many give cheap calls |
| `--library ADDRESS` | Moves shared mathematics to a second contract at this address |
| `--example JSON` | A creation that succeeds, if the search finds none. See [State](core-language.md#state) |
| `--jobs N` | Proves up to N paths of a method at the same time. The default is 6, and up to 14 on a machine with 16 or more threads and 12 GB of free memory. It changes the time and not the result |
| `--memory GB` | How much memory Lean may use for a proof. The default is what is free on the machine or in its container, but at least three quarters of the whole. At this limit the command says so and names what is open. Nothing is decided then about the parts that it had not finished |
| `--callee SOURCE PACKAGE` | The package of a contract that the source calls as `certified`. For a contract that the source creates it is optional, because `build` makes that package itself |
| `--clock N` | Assumes block times below 2^N seconds, with N from 32 to 256, and the certificate says so |
| `--block-gas-limit N` | The gas limit of one transaction, 16,777,216 by default and 2^32 at most. Every method has to fit, with 40 gas for each byte of its longest arguments too |

`verify` takes the last three as well, because they are a part of what is proved. Give the same callees as for `build`, and choose the limits that you rely on. It also takes `--jobs` and `--memory`.

## Verify a package

Supply the source that you reviewed yourself. The verifier reads the expected behavior from that file alone. The copy in the package could describe a different contract, and even a changed space makes `verify` refuse it.

A script that has to be sure should ask for both: exit code 0, and `"status": "verified"` in the output of `--json`.

<!-- sh: cp examples/auto/Allocation.hence contract.hence && hence build contract.hence package -->
```sh
report=$(hence verify contract.hence package --json) &&
  printf '%s\n' "$report" | grep -q '"status": "verified"'
```

## Change a requirement

Try changing the initial budget to 9,000. Both the constructor and the invariant must change. Keep the original package.

```sh exit=3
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

## Troubleshooting

See [Troubleshooting](troubleshooting.md) for complete messages and their fixes.

- **Missing Lake**. Install Elan and make sure `lake` is on your PATH. The command selects Lean 4.35.0 even inside a different Lean project.
- **Disk usage**. The compiled engine lies in `~/.cache/hence/`. Set `XDG_CACHE_HOME` to an absolute directory to relocate it. Each engine revision has a separate directory. For this version it took 750 MB, the installed package 42 MB, and Lean 4.35.0 itself 3 GB. You can remove unused versions while Hence is stopped.
- **Output exists**. Use a new path for `build`. Give `verify` the matching path and flags.
- **Rejected**. The report names the open condition with its method and line. A failed proof alone does not show that a counterexample exists.
