# Hence CLI

Install the prebuilt archive on Linux x86-64 with glibc 2.27 or later. You need Node.js 18+, npm, tar, gzip and [Elan](https://lean-lang.org/install/) with `lake` on your PATH. Check the download against a trusted SHA-256 digest before installing.

```sh
npm install --global ./hence-lang-cli-0.1.0-alpha.3.tgz
hence --version
hence --help
```

The archive contains the compiler, verifier, examples, a private CPython 3.12 runtime and the Z3 and cvc5 bindings. You can install the archive offline with `--offline --ignore-scripts`. No system Python, pip, virtual environment or npm registry account is needed. The first build may need network access for Elan to fetch Lean and Lake 4.35.0.

## Try a contract

In a new directory, run

```sh
hence examples
src=examples/auto/Allocation.hence
out=.work/Allocation
hence explain "$src"
hence build "$src" "$out"
hence verify "$src" "$out"
hence prove examples/core/properties/Allocation.hence --package "$out"
```

The first command compiles the engine, and the first `build` also its tactics. Together this takes several minutes, once for each version. `hence examples` refuses to overwrite an existing `examples/` directory. The [guide](../docs/index.md) explains the contract and the output, and [the command page](../docs/cli.md) has all options.

## Profiles of the alpha

Sources and packages that were made for alpha.3 need `--engine alpha`, or the name of a profile. The rest of this page is about them.

```sh
hence prove "$src" --engine alpha --nondecreasing fees --out Fees.lean
hence build "$src" .work/Auto --engine auto
hence verify "$src" .work/Auto --engine auto
hence prove "$src" --engine alpha --nondecreasing fees --out Fees.lean --check --package .work/Auto
```

The first proof covers the source model alone. The final command reconstructs that proof, compares it to `Fees.lean` and lifts the result to the verified package. Use the same source, claim and trust policy each time.

For a negative test, run `hence demo incidents --case ShareBurn`. Lean should accept the reference implementation and reject a change in rounding.

Lean files can run code. Review them and their imports before passing `--engine fixed`. The default verification policy of the profiles uses the Lean kernel. Pass the same `--trust z3` or `--trust cvc5` to both build and verify to admit solver results. Inspect `trust.json` for actual dependencies. The separate Anvil benchmarks and workload tools require a source checkout and the benchmark toolchain.

## Replay two deployed systems

The npm examples include the exact Cancun inputs for the two-pool exchange and the three-coin pool. After `hence examples` the following commands work outside the checkout. The initial Lean compilation can take several minutes.

```bash
hist=examples/historical
market=(--engine market --trust native --replay "$hist/market" --compare)
pool=(--engine three-pool-linked --trust native --replay "$hist/three-pool" --cover)
factory=(--engine market-factory --trust native --requests "$hist/Factory.full.json" --cover)
hence build "$hist" LiveFactory "${factory[@]}"
hence verify "$hist" LiveFactory "${factory[@]}"
hence build "$hist" Exchange "${market[@]}" --cover
hence verify "$hist" Exchange "${market[@]}" --cover
hence verify "$hist" Exchange "${market[@]}" --requests "$hist/Exchange.requests.json"
hence build "$hist/three-pool" Pool "${pool[@]}"
hence verify "$hist/three-pool" Pool "${pool[@]}"
```

The pool example includes `Public.hence` for methods and events and `ThreePool.hence` for the fee rule. Copy them to a new directory to edit the pool. The supplied receipts describe the original pool. Omit `--replay` and `--cover` until you have a journal for your changes.

Check the final JSON for 173 transactions and 190 child calls on Market, and 64 transactions and 47 child calls on ThreePool. With `--cover`, the `coverage` report should show all 35 entries across both Market pools (including `receive`) and all 38 on ThreePool.

The live factory example checks three deployments, two registrations and 166 requests in one certificate. The two successful factory calls to `setup` count toward the 35 exchange entries. The shorter `Factory.requests.json` works without `--cover`.

The five calls in `Exchange.requests.json` target token A starting immediately after deployment. Verify them separately without `--cover`. The recorded histories cover specific inputs. Read the separate history theorems and their assumptions in the [CLI guide](../scripts/hence.md#which-histories-does-the-certificate-cover).

## Cache and removal

On first use the launcher checks the bundled engine's SHA-256 and extracts it into `$XDG_CACHE_HOME/hence/<digest>` or `~/.cache/hence/<digest>`. Each revision has its own writable Lake workspace. Keep this directory private. An absolute `XDG_CACHE_HOME` overrides the default. Run `npm uninstall --global @hence-lang/cli` to remove the command. You can delete unused cache directories while Hence is stopped.

## Build from Git

On a Linux x86-64 builder with Git, Bash, curl, GNU tar, gzip, unzip and sha256sum, run `npm install --global .` from a Git checkout. For a portable installation on another machine with the same platform, build the archive first.

```sh
npm run bundle
npm test -- --packed
```

The archive is written to `dist/`. The prepare script packs tracked engine inputs from your working tree. It checks the SHA-256 of the pinned python-build-standalone distribution and solver wheels and checks their versions against `requirements-solvers.txt`. It caches downloads under `.work/npm-cli/`. Hence's own code is under the MIT licence. The runtime license is in `python/lib/python3.12/LICENSE.txt`, solver notices are in its `site-packages` directory, and `npm/licenses` covers the libraries linked into them. The [list of third-party files](../design/third-party.md) names all components.

`npm test` builds a new archive and tests the profiles of the alpha in a temporary npm prefix. `npm test -- --core` tests the default engine from an existing archive. The test blocks system Python, verifies a contract and a property, rejects a changed source, checks both solver policies and compares their bytecode. It also checks the ShareBurn example. Run `npm test -- --packed` to reuse an existing archive. The package is private to prevent accidental registry publication.

### Test the frozen Auto contracts

This opt-in checkout test needs Python 3.10+ and the pinned Anvil. Allow several hours for the full run. After `npm run bundle`, run

```sh
python3 bench/toolchain.py --only anvil
bash npm/holdouts.sh
```

The script installs the archive from `dist/` offline in a temporary npm prefix. To test a specific archive of the same version, pass its path to `bash npm/holdouts.sh`. The script checks the frozen sources and scenarios in `tests/auto/holdout-*` before starting Lean.

For each contract it runs `explain`, proves the requested property, builds with `--engine auto --qualify`, moves the package and repeats qualification with `verify`. It compares the reports, checks the gas bounds and entry coverage against the ABI, then replays the property with `prove --check --package` under the default kernel policy.

| Contract | Property |
| --- | --- |
| StagedVault | `--nondecreasing-ratio backing supply` |
| ReserveCredit | `--constant 'cash + loans'` |
| ExitVault | `--nondecreasing-ratio backing shares` |
| RevolvingMarket | `--constant 'idle + standby + principal'` |

Finally, `scripts/test_auto_holdouts.py` deploys the moved packages on Cancun Anvil. The JSON report covers six deployments, 50 successful calls and 41 reverts across all four contracts, including checks of return values, storage rollback, getters and malformed addresses.

#### Run the third pair separately

Use `--third` to select [GrainReserve and BondDesk](../tests/auto/holdout-3/README.md), frozen for candidate `3de372ba`. This runs the same offline installation, qualification, package relocation and strict property replay. Both qualification commands use the supplied `paths.json` files for all ten ABI entries. The runner checks the pinned manifest and its seven files before invoking the CLI.

```sh
bash npm/holdouts.sh --third
```

An optional archive path can follow `--third`. GrainReserve requests `--nondecreasing-ratio sacks slips` through subscriptions, redemptions and closure. BondDesk requests `--constant 'floatCash + principal'` through collateral deposits, lending and settlement. Both model local books. The operator handles custody and transfers outside the model.

To check the frozen inputs alone, or replay previously built packages named `GrainReserve/` and `BondDesk/` under `out/`, run the corresponding command from the checkout root.

```sh
python3 -B scripts/test_auto_holdouts.py --third --parse-only
python3 -B scripts/test_auto_holdouts.py --third --packages out
```

The replay starts a fresh deployment for each of seven histories and sends all 57 calls from the specified addresses. Expect 29 successes, 28 reverts and 165 getter checks including the initial states. The test checks the ABI, installed code, exact return or revert data, event topics and arguments, and storage preservation on failure or reads. These observations cover the recorded transactions. The separate CLI verification checks the proof for the supplied bytecode.
