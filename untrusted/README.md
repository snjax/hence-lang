# Untrusted components of the alpha

The [release](../docs/alpha.md) includes the compiler, optimizer, proof generators, helper lemmas, tests and benchmarks. In Git, see [backend](../backend), [Hence](../Hence), [scripts](../scripts), [tests](../tests) and [bench](../bench). The [trusted module list](../trusted/README.md) identifies the files that require audit.

The [packer](alpha.py) collects sources from the commit and includes two verifiable packages. The [replay script](replay_alpha.py) rebuilds and verifies both. Packaging alone cannot establish bytecode correctness. Check the final statement using the [development workflow](../docs/development.md).

## Check the alpha.3 release

Follow the [release procedure](../docs/alpha.md) to verify the unpacked files against Git and replay both included certificates. The source archive and npm package share the version in [package.json](../package.json). The [engineering notes](../ALPHA.3.md) distinguish checks of those artifacts from earlier experiments.

## Replay the alpha.2 examples with current tools

Run `python3 -B untrusted/replay_alpha.py --compat` in the current checkout. The test uses the two original sources and the [frozen packages](../tests/alpha.2/artifacts) without downloading a release. Inside an unpacked release, run `python3 -B untrusted/replay_alpha.py` with its own tools to verify both shipped packages directly.

| Example | What the current tools accept |
| --- | --- |
| [Count](../examples/fixed/Count.lean) | The original Fixed package verifies. Rebuilding reproduces every file and proving `increase` reproduces `CountProof.lean`. |
| [Claim](../examples/auto/Claim.hence) | The original Auto proof fails the current statement check. Rebuild from source and verify the new package. Only `AutoProof.lean` and `manifest.json` change. The ABI, initcode, runtime and plan stay identical. |

The current [Auto verifier](../scripts/verify_auto.py) also requires evidence of `DSL.Contract.Determined`. Keep that check when migrating Claim. The regression changes one runtime byte in the newly verified package, updates its manifest and requires the verifier to reject it. These results cover the two shipped examples only.

The [checksums](../tests/alpha.2/sha256.json) are the 16 relevant SHA-256 entries from `alpha.json` in `hence-0.1.0-alpha.2.tar.gz` at revision `b02b721f89c32cc1ba2291694c73dd9f36c05df0`. The archive SHA-256 is `3f35ea82763830b770367fcad01b1777db1563a0ebc3562e24a3eab418a766fe`.
