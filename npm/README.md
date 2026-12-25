# Hence CLI

Install the prebuilt archive on Linux x86-64 with glibc 2.27 or later. You need Node.js 18+, npm, tar, gzip and [Elan](https://lean-lang.org/install/) with `lake` on your PATH. Check the download against a trusted SHA-256 digest before installing.

```sh
npm install --global ./hence-lang-cli-0.1.0-beta.1.tgz
hence --version
hence --help
```

The archive contains the compiler, the verifier, examples, a private CPython 3.12 and the bindings of Z3 and cvc5. You can install the archive offline with `--offline --ignore-scripts`. No system Python, pip, virtual environment or npm registry account is needed. The first command that reads a contract may need network access for Elan to fetch Lean and Lake 4.35.0.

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

The first command that reads a contract compiles the engine, and the first `build` also its tactics. Together this takes several minutes, once for each version. `hence examples` refuses to overwrite an existing `examples/` directory. The [guide](../docs/index.md) explains the contract and the output, and [the command page](../docs/cli.md) has all options.

## Cache and removal

On first use the launcher checks the bundled engine's SHA-256 and extracts it into `$XDG_CACHE_HOME/hence/<digest>` or `~/.cache/hence/<digest>`. Each revision has its own writable Lake workspace. Keep this directory private. An absolute `XDG_CACHE_HOME` overrides the default. Run `npm uninstall --global @hence-lang/cli` to remove the command. You can delete unused cache directories while Hence is stopped.

## Build from Git

On a Linux x86-64 builder with Git, Bash, curl, GNU tar, gzip, unzip and sha256sum, run `npm install --global .` from a Git checkout. For a portable installation on another machine with the same platform, build the archive first.

```sh
npm run bundle
npm test -- --packed
```

The archive is written to `dist/`. The prepare script packs tracked engine inputs from your working tree. It checks the SHA-256 of the pinned python-build-standalone distribution and solver wheels and checks their versions against `requirements-solvers.txt`. It caches downloads under `.work/npm-cli/`. Hence's own code is under the MIT licence. The runtime license is in `python/lib/python3.12/LICENSE.txt`, solver notices are in its `site-packages` directory, and `npm/licenses` covers the libraries linked into them. The [list of third-party files](../design/third-party.md) names all components.

`npm test` builds a new archive and tests it in a temporary npm prefix, and `npm test -- --packed` tests the one that is there. The test hides the Python of the system. It builds, moves and verifies a contract, proves its properties, changes the economics of another one and repeats this, and requires a rejection of a changed source and of changed bytes.
