# Hence 0.1.0-alpha.2

Use the [npm CLI](index.md#install-hence) for contract development. The separate source archive and its release tests require Linux, Python 3.11+, Lean 4.35.0 and Lake. The [toolchain file](../lean-toolchain) pins Lean. The two reference contracts require no Z3, cvc5 or Anvil. Allow several minutes for the first build.

Start with the [language guide](language.md) and the [development workflow](development.md). Review the [trust assumptions](trust.md) and [gas benchmarks](gas.md).

## Changes in alpha.2

Use `UInt` for amounts in new contracts. Existing DSL declarations using `Nat` keep the same meaning. [Arithmetic rules](language.md#state-and-values) distinguish an undefined operation from a valid result of zero. Fixed checks the dependencies of [Lean helpers](fixed.md#importing-lean-helpers) across module boundaries. A library that previously relied on truncating subtraction or division by zero may now fail to build.

## Verify the archive

Run the following commands in the directory containing the archive and checksum file.

```sh
sha256sum -c hence-0.1.0-alpha.2.tar.gz.sha256
tar -xzf hence-0.1.0-alpha.2.tar.gz
cd hence-0.1.0-alpha.2
python3 -B untrusted/alpha.py check
python3 -B untrusted/replay_alpha.py
python3 -B scripts/check_evm_closure.py
python3 -B scripts/check_alpha_closure.py
```

Compare the checksum with a value received through a trusted channel. The manifest `alpha.json` records the Git commit and the SHA-256 digest of each shipped file except the manifest itself. From a trusted checkout at that commit, run `python3 -B untrusted/alpha.py check /path/to/unpacked/release --against-git` to compare the sources with HEAD. Verify the artifacts separately against local sources.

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

The packer reads the tracked files from HEAD and the two packages from the given directory. It writes the archive and checksum to `dist/`. Check an unpacked copy before distributing it.
