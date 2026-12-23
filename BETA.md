# Hence beta plan

The beta has one engine. A developer writes a protocol as mathematics in `.hence`. The compiler finds an implementation, and Lean checks one theorem about the exact creation and runtime bytes. [design/Core.md](design/Core.md) is the binding contract for that engine. This page says what must pass before a release.

**Status.** No Core milestone passes yet. The released version is [alpha.3](docs/alpha.md), and its profiles remain available. The [evidence collected for those profiles](design/legacy-evidence.md) is kept separately and does not count toward the Core milestones.

## Acceptance test

Give an engineer the installed CLI and a new DeFi specification. They change its economics, build it, prove a property of the model and verify the deployment independently. They need no compiler patch, no Lean proof about their contract and no knowledge of internal profiles.

## What every Core certificate must say

For these bytes and every caller, input, gas budget and call history, the behavior is the one the specification requires, except with a stated probability over the hash oracle.

| Requirement | Consequence for a release |
| --- | --- |
| Explicit gas bound | Every method and the constructor have a proved bound that fits a block limit, 30,000,000 gas by default. A package without one does not verify. |
| No undeclared reverts | A request reverts only where the specification fails, where the ABI rejects it or when gas is short. `hence explain` lists every condition, including implicit ones. |
| Convergence | A runtime check of a solver result does not replace a proof that the solver returns the solution. |
| Storage | The theorem holds for every hash function without a collision among the queried preimages. The probability of a collision has a proved bound in the random oracle model. No certificate assumes separated keys. |
| Representable values | If a reachable value does not fit, the build fails and shows the state. The compiler never adds a restriction. |
| One mechanism | No rule depends on a contract, method or field name. |

The [trust assumptions](docs/trust.md#core-engine) list what a reader still has to believe.

## Milestones

A milestone passes when its row in [tests/core/milestones.json](tests/core/milestones.json) is marked ready and the [Core suite](untrusted/core_suite.py) accepts it together with its negative controls.

| Milestone | Specification | What it must show | Status |
| --- | --- | --- | --- |
| `limits` | [Limits.hence](examples/auto/Limits.hence) | A local contract goes through the whole engine | Pending |
| `token` | [Token.hence](examples/fixed/Token.hence), unchanged | Hashed allowances without a separation premise, no extra revert and lower gas than the indexed build | Pending |
| `slice` | One 3pool `exchange` with two certified tokens | The curve is given as an equation. Every admitted exchange succeeds with the correct payout. A failed second transfer rolls everything back | Pending |
| `three-pool` | 3pool and its LP token | All methods, entirely in `.hence` | Pending |
| `uniswap-v1` | Uniswap V1 exchange and factory | All methods, entirely in `.hence` | Pending |

"Entirely in `.hence`" excludes Lean definitions of the protocol's mathematics. The historical ThreePool profile still has some, so its package does not satisfy the milestone.

The suite checks each case as follows. It builds the package, moves it to another directory and verifies it again. Both reports must match, name the hashes of the actual files, list no premises, stay within the block gas limit and give exactly the expected kinds of revert. It then requires a rejection when the source changes, when an opcode changes in both images, when the runtime differs from the installed code, when the hints are missing and when the block limit is too low. A crash or an unsupported construct does not count as a rejection.

## Requirements without a Core milestone

[TASK.md](TASK.md#release-criteria) also asks for the following. The legacy regressions cover each of them for specific examples. No Core milestone does yet, so each needs a milestone or a recorded decision to defer it.

| Requirement | Covered today by |
| --- | --- |
| Inline and separately deployed libraries | [Placement tests](scripts/test_placement.py) |
| Upgrades with proven migrations | [Migration tests](scripts/test_bounded_upgrade.py) |
| Protection against observing intermediate states, explicit permitted reentrancy | [Publication](scripts/test_publication.py) and [flash loan](scripts/test_land_flash.py) tests |
| Lower deployment and call gas than solc, Solar and Lithe | The `gas` suite, on legacy packages |
| Model properties carried to the bytecode | [Property pairs](untrusted/property_pairs.py) |

## Unseen projects

After the last milestone the compiler and verifier are frozen. A separate author who has not seen the engine writes two projects from the public documentation: a share vault and a collateralized lending market. Both must build and verify with the installed CLI, unchanged. Follow the [recorded procedure](docs/pair-round.md). Any fix to the engine starts a new candidate and needs a new pair. The pairs used so far are regressions now and cannot show generality.

## Release gates

All suites must pass on one clean commit. The installed checks must use one npm archive.

| Suites | What they check |
| --- | --- |
| `core` | Every Core milestone and its negative controls. Fails while any milestone is pending |
| `compiler`, `linked`, `engine` | Regressions of the legacy profiles, linked certificates and package replay |
| `cancun`, `cancun-market`, `cancun-programs` | Execution of the legacy packages on a pinned Anvil |
| `stable-baseline`, `stable-view`, `stable-fees`, `stable-curve` | Proof, replay and execution of eight Stable variants, two per job |
| `gas` | Fresh gas measurements against solc, Solar and Lithe |
| `archive` | The npm archive and an offline installation |
| `protocols`, `holdouts`, `holdouts-third`, `properties` | The same archive, installed outside the checkout |

Run one suite with `python3 -B untrusted/beta_ci.py SUITE`. Each suite is a separate job and starts from an empty Lake cache. Run `archive` before the four installed suites, in the same checkout. `python3 -B untrusted/beta_ci.py jobs --candidate` prints the full list.

A [workflow run](.github/workflows/beta.yml) on a push covers `compiler`, `linked`, `engine`, the three Cancun suites, `archive` and the finished Core milestones. Starting the workflow by hand runs every suite and then reconciles the reports.

```sh
python3 -B untrusted/beta_ci.py summary
```

The summary requires a report from every suite, the same clean commit at the start and end of each run, the exact commands, successful exits, matching log digests and one archive digest. For reports from several checkouts, pass the JSON paths. Keep the logs next to them and the archive one directory above. The summary checks that the evidence is consistent. It does not authenticate the machine that produced it.

The legacy profiles stay in the gates as regressions until Core replaces them. They get fixes but no new features.

## Before publishing

1. The Core milestones and the unseen projects pass on the candidate.
2. `summary` accepts all reports, and its output is published with the archive.
3. The documentation describes the candidate. Its "pending" notes match what the candidate passes.
4. Gas losses against other compilers are published next to the gains.
5. The owner has decided on the licence and on the [third-party files](design/third-party.md) in the repository and the archive.
6. The version changes in one commit: `package.json`, the release page whose title must match it, and the archive names in the installation guides.

## Outside the beta

Other forks and chains, a smaller trusted base, reconstruction of solver proofs in the kernel, an independent audit and equivalence to the historical deployments. [TASK.md](TASK.md) defers solver trust until after the first release.
