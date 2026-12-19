# Untrusted components of the alpha

The [release](../docs/alpha.md) includes the compiler, optimizer, proof generators, helper lemmas, tests and benchmarks. In Git, see [backend](../backend), [Hence](../Hence), [scripts](../scripts), [tests](../tests) and [bench](../bench). The [trusted module list](../trusted/README.md) identifies the files that require audit.

The [packer](alpha.py) collects sources from the commit and includes two verifiable packages. The [replay script](replay_alpha.py) rebuilds and verifies both. Packaging alone cannot establish bytecode correctness. Check the final statement using the [development workflow](../docs/development.md).
