# Hence 0.1.0-alpha.3 engineering notes

The [release guide](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/alpha.md) covers installation, archive checks and migration. This snapshot targets Lean 4.35.0 and a subset of Cancun. It is for local evaluation. The [beta acceptance plan](BETA.md) remains open.

## Published files

The [annotated tag `v0.1.0-alpha.3`](https://github.com/snjax/hence-lang/releases/tag/v0.1.0-alpha.3) points to [`912d61c751a25fac022f66fb3039d379e2fd838e`](https://github.com/snjax/hence-lang/commit/912d61c751a25fac022f66fb3039d379e2fd838e). Confirm the commit with `git rev-parse 'v0.1.0-alpha.3^{commit}'` in a checkout containing the tag. The source archive records this revision in `alpha.json`.

| GitHub release asset | SHA-256 |
| --- | --- |
| `hence-0.1.0-alpha.3.tar.gz` | `a968cad6fd71675c2b1cbc6e68ecbafa5f8bebbf422d97eb6917bc61a5225a90` |
| `hence-lang-cli-0.1.0-alpha.3.tgz` | `f015893ce643736ae49fb3c58d9bd347b1da86de55365bf0c22604f9c1e9b210` |

Use each matching `.sha256` file with `sha256sum -c` as shown in the [release guide](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/alpha.md). GitHub Pages [rebuilds the CLI](website/README.md#github-pages) from the published branch. A different npm packer can change the archive digest even when all members have identical contents. Use the tagged downloads for exact reproduction. Documentation corrections on `main` leave the published archives and tag unchanged.

## What a reviewer can reproduce

Start with a specification obtained independently of the generated package. Run the [indexed token example](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/hence.md) to separate three questions.

| Question | Evidence | Boundary |
| --- | --- | --- |
| Does the protocol preserve supply? | `hence prove` checks the model alone. [Relation projections](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/Property/Relation.lean) describe writes and unchanged fields. | The property quantifies over admitted transitions. It cannot show that a particular call succeeds. |
| Do the supplied bytes implement that protocol? | [Verification](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/verify_auto.py) rebuilds the expected claim from the source and literal creation and runtime images. [Delivery checks](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/delivery_closure.py) check the theorem type and ABI dependencies for the selected profile. | The model fixes the entry conditions and EVM subset. A proof for one image cannot certify different bytes. |
| Can the model result be used on those bytes? | The [history theorem](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Relation/Property.lean) transports the scalar property to finite direct call histories, including rollback. A successful constructor establishes a valid representation. | The indexed profile has a fixed storage and code address. It excludes arbitrary linked callers and proxy upgrades. |

The default account book and indexed Auto have different storage assumptions. Use `--engine auto` explicitly for the indexed build. The first positive grant for a spender allocates a permanent ID. The owner and ID identify one slot without a hash separation premise. A full registry can reject a new grant. The [funding theorem](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Relation/Funding.lean) includes that outcome. Frame gas bounds exclude transaction overhead and refunds. Use [measured receipts](docs/gas.md) for workload comparisons.

## Changes under test

| Area | What changed | Regression or review point |
| --- | --- | --- |
| Scalar properties | A source proof can be checked against an indexed batch deployment. | [Mixed relations](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_relation_mixed.py) renames the relation and transfer method, changes the debit policy and checks reuse of the original proof text. Increasing issued supply must invalidate constancy while preserving monotonicity. |
| ThreePool | The compiler accepts a bounded rounding offset in the product fee and can infer more than one indexed swap from the source. Swaps sharing a quote must agree on rounding. | [Exchange tests](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_fixed_exchange.py) compare emitted bytes, traces and alternative argument orders. See the [rounding example](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/historical/ThreePool.md). This profile has specialized math and deployment requirements. |
| Market | The checked deployment can yield the executable prefix of a finite request list and a prediction for local LP reads and updates after that prefix. | [Recompilation test](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_market_recompile.py) changes the mint threshold. [Forecast](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Market/NetworkForecast.lean) requires funding, LP key separation, a free guard, valid direct inputs and enough gas. It excludes swaps and external calls. |
| Linked deployments | Verify constructor images, peers and receipt assumptions for each supported network. | [Coverage guide](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/status.md) distinguishes a recorded execution from a theorem over all admitted histories. |
| Generality | Replay one property across two implementations and qualify new specifications with a frozen CLI. | [Property pairs](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/untrusted/property_pairs.py) and the [independent pair procedure](docs/pair-round.md) keep changes to the compiler separate from new submissions. |

## Release checks

The CLI and the split source archive use the version in [package.json](package.json). Run the following from a clean checkout at the release tag. The npm build needs the pinned runtime and solver downloads or a populated packer cache. The website build requires [these dependencies](website/requirements.txt).

```sh
npm run bundle
prefix=$(mktemp -d)
npm install --offline --ignore-scripts --global --prefix "$prefix" ./dist/hence-lang-cli-0.1.0-alpha.3.tgz
"$prefix/bin/hence" --version
python3 -B website/build.py --with-cli --base-url https://hence-lang.org --repository https://github.com/snjax/hence-lang --revision "$(git rev-parse HEAD)"
python3 -B website/check.py
```

Follow the [archive procedure](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/alpha.md#build-an-archive-from-git) to build Claim and Count. Verify the manifest against the selected Git commit **before** replay. Replay compares the ABI and bytecode, checks the Count postcondition, rejects a changed Claim opcode even with a recomputed manifest, and tests the imported arithmetic helpers.

For contributors, the checks below exercise different parts of the release. Use the pinned [solvers](requirements-solvers.txt) for the wider suite. Anvil is needed for the optional chain tests.

```sh
lake build
python3 -B scripts/check_evm_closure.py
python3 -B scripts/check_alpha_closure.py
python3 -B scripts/test_delivery_closure.py
python3 -B scripts/test_market_imports.py
python3 -B untrusted/test_beta_ci.py
python3 -B untrusted/test_property_pairs.py
python3 -B untrusted/replay_alpha.py --compat
```

The execution inventory contains **139 declarations and 690 lines**, or **141 and 694** including input predicates. This count excludes proofs, DSL interpretation, ABI handling and verifier code. The reference statement check visits **208 modules**. The [delivery inventories](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/trusted/README.md) cover **103 profiles**. These counts describe audit scope. They do not count proved contracts.

The reference packages use kernel mode. The [trust guide](docs/trust.md) lists the extra assumptions of native, Z3 and cvc5 modes. Read the report for the exact request. Reusing a model proof does not transfer a native trust report to a new package.

## Results at the alpha freeze

The last code change for this release was [`931ad411`](https://github.com/snjax/hence-lang/commit/931ad4118ca4eed9f17a5020e3d7858ef9960d0d). Later documentation edits leave the engine and tests unchanged.

- All 29 delivery inventory tests passed. A linked build with two indexed swaps exposed a missing dependency on `Hence.IR.Auto.Inference`. The checker rejected the certificate. The fix records that dependency for the eight ThreePool statement profiles and leaves the ABI inventories unchanged. The [39-method case](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_three_pool_exchanges.py) passed linked certification with six native facts. The inventory regression covers the other profiles without rebuilding every certificate.
- The split archive passed replay of both packages, the changed-opcode rejection, imported arithmetic checks and both closure checks. The alpha.2 compatibility run confirmed that Claim needs a new proof. The two report test suites passed 11 and 7 cases respectively.
- An indexed token with six methods passed the supply check with native evaluation. The renamed token with unconditional debit passed strict proof reuse. The edited grants example passed monotonicity and failed constancy as expected.
- The Market threshold experiment used two pools, 173 receipts and 188 nested calls. The separate import check counted 38 fee-independent modules. This is a targeted experiment on the change integrated in [`3b72ccbf`](https://github.com/snjax/hence-lang/commit/3b72ccbf), independent of the full beta run.

## Evidence still needed for beta

The [eight-suite baseline](bench/results/beta_c3d15769.json) belongs to an earlier revision. Gas tables also preserve their original inputs and comparator versions. The [eleven-profile report](bench/README.md#reproduce-the-historical-inputs) and [account benchmarks](bench/accounts.md#how-to-repeat-measurements) use the earlier `Nat` spelling. Their offline checks pass at `accd5113` and reject the changed sources in alpha.3. Do not combine those results with alpha.3 checks to claim a beta pass.

The next candidate needs a clean run of all [current suites](untrusted/beta_ci.py) on one revision, with one CLI digest for the installed checks. This includes fresh gas measurements, the linked suite, historical edits and a repeat of the [third independent pair](tests/auto/holdout-3/README.md), which passed separately with the CLI built at `3de372ba`. The [beta plan](BETA.md) records the acceptance criteria and reproduction commands. Broader EVM coverage, production deployment assumptions and independent audits remain separate work.
