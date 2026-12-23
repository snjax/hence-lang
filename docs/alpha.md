# Hence 0.1.0-alpha.3

Use the [npm CLI](index.md#install-hence) for contract development. The separate source archive and its release tests require Linux, Python 3.11+, Lean 4.35.0 and Lake. The [toolchain file](../lean-toolchain) pins Lean. The two reference contracts require no Z3, cvc5 or Anvil. Allow several minutes for the first build.

Start with the [language guide](language.md) and the [development workflow](development.md). Review the [trust assumptions](trust.md) and [gas benchmarks](gas.md).

## Install the tagged CLI

The [GitHub prerelease](https://github.com/snjax/hence-lang/releases/tag/v0.1.0-alpha.3) pins `v0.1.0-alpha.3` to [`912d61c7`](https://github.com/snjax/hence-lang/commit/912d61c751a25fac022f66fb3039d379e2fd838e). Check the [system requirements](index.md#install-hence), then download the `.tgz` and its `.tgz.sha256` file from that release. From the download directory, run

```sh
sha256sum -c hence-lang-cli-0.1.0-alpha.3.tgz.sha256
npm install --global --offline --ignore-scripts ./hence-lang-cli-0.1.0-alpha.3.tgz
hence --version
```

Expect `hence 0.1.0-alpha.3`. The website rebuilds the CLI when documentation changes. Always use the checksum distributed with the exact archive you downloaded. The [engineering notes](../ALPHA.3.md#published-files) list both GitHub asset digests.

## What to try in alpha.3

1. [Prove a property before compilation](no-arbitrage.md). For Stable, the property rules out a net gain across all committed swaps when the history closes in the other assets. It does not bound a single trader's profit in a market with other participants.
2. [Reuse a token proof](cli.md#check-an-indexed-token). Prove that `supply` stays constant, compile the token with indexed allowances and check the same proof against the deployment. Each new spender with a positive allowance consumes a permanent ID.
3. [Check gas and reachability](verification.md#gas-and-reachability). On supported Auto contracts, `--qualify` asks for a sufficient frame budget and a successful example for every method. An example demonstrates that a method is usable. The specification still determines which requests may revert.

See [coverage by profile](status.md) for linked contracts, upgrades and the specialized Market and ThreePool examples. Read the [engineering notes](../ALPHA.3.md) for the tests behind this release and the remaining beta checks.

## Upgrading from alpha.2

Rebuild from the approved specification in a fresh directory. The verifier now checks that the Auto specification determines its result. The original Claim proof fails that check. Rebuilding changes its proof and manifest while retaining its bytecode and ABI. Count retains its package and postcondition. Run `python3 -B untrusted/replay_alpha.py --compat` to check the [frozen examples](../untrusted/README.md).

Use `UInt` for amounts in new contracts. Existing DSL declarations using `Nat` keep the same meaning. [Arithmetic rules](language.md#state-and-values) distinguish an undefined operation from a valid result of zero. Fixed checks the dependencies of [Lean helpers](fixed.md#importing-lean-helpers) across module boundaries. A library that previously relied on truncating subtraction or division by zero may now fail to build.

## Verify the archive

Download `hence-0.1.0-alpha.3.tar.gz` and its checksum from the [GitHub prerelease](https://github.com/snjax/hence-lang/releases/tag/v0.1.0-alpha.3). The custom archive includes the two reference packages and the audit directories. GitHub's automatic source snapshots omit these generated files. Run the following commands in the download directory.

```sh
sha256sum -c hence-0.1.0-alpha.3.tar.gz.sha256
tar -xzf hence-0.1.0-alpha.3.tar.gz
cd hence-0.1.0-alpha.3
python3 -B untrusted/alpha.py check
python3 -B untrusted/replay_alpha.py
python3 -B scripts/check_evm_closure.py
python3 -B scripts/check_alpha_closure.py
```

Compare the checksum with a value received through a trusted channel. The manifest `alpha.json` records the Git commit and the SHA-256 digest of each shipped file except the manifest itself. To compare the sources with Git, run the following from a trusted checkout. Replace the path with the absolute path to the extracted directory. This uses a separate checkout so newer documentation on `main` cannot affect the comparison.

```sh
git worktree add --detach ../hence-alpha-check v0.1.0-alpha.3
cd ../hence-alpha-check
python3 -B untrusted/alpha.py check /path/to/unpacked/release --against-git
```

Verify the artifacts separately against local sources.

The [trusted](../trusted/README.md) and [untrusted](../untrusted/README.md) directories contain the physical files in the archive. Paths such as `Hence/EVM/Machine.lean` and those under `backend/` use hard links. Editing one path can change the other. Build from the release root and use a separate Git worktree for modifications.

## Two reference contracts

| Source | Creation | Runtime | Coverage |
| --- | ---: | ---: | --- |
| [Claim](../examples/auto/Claim.hence) | 137 bytes | 119 bytes | Conditional debit, event, typed revert |
| [Count](../examples/fixed/Count.lean) | 107 bytes | 78 bytes | Read and increment a counter, check an additional postcondition |

Both `artifacts/Claim` and `artifacts/Count` contain bytecode, ABI and proof files. For successful `increase` calls in the covered direct histories, `artifacts/CountProof.lean` proves `result.total == total + args.n`. The statement leaves open whether any particular call succeeds.

The [release test](../untrusted/replay_alpha.py) verifies both packages against source, rebuilds them, compares bytes and ABI, and replays the extra Count proof. It changes the first opcode of Claim, recomputes the hash and checks for rejection. It also [compiles a separate Lean library](../scripts/test_uint_imports.py) and checks accepted and rejected imports. Use `lake build` to build the full library. The archive also contains other profiles and past experiment results. The release test skips historical protocol checks and gas benchmarks.

## Build an archive from Git

From a clean worktree at the selected commit, use the checkout CLI to build the reference packages.

```sh
export PATH="$PWD/bin:$PATH"
mkdir -p .work/alpha
hence build examples/auto/Claim.hence .work/alpha/Claim --engine auto
hence build examples/fixed/Count.lean .work/alpha/Count --engine fixed
hence prove examples/fixed/Count.lean --engine fixed --post increase 'result.total == total + args.n' --package .work/alpha/Count --out .work/alpha/CountProof.lean
python3 -B untrusted/alpha.py pack .work/alpha
```

The packer reads the tracked files from HEAD and the two packages from the given directory. It writes the archive and checksum to `dist/`. Check an unpacked copy before distributing it. Run `npm run bundle` separately to create the installable CLI for Linux x86-64.
