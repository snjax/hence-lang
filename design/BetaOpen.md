# What the beta still needs

Everything that [BETA.md](../BETA.md) demands for the release and that is not there yet, as of 24 December 2026. The names in the last column are the development streams. "Owner" is the owner of the project, who alone decides about publishing.

## The engine

| Demand | State | Who |
| --- | --- | --- |
| `three-pool` passes with its controls | No verdict about the whole pool yet. Token and CurveLP verify | core-paths, core-upgrade |
| `uniswap-v1` passes with its controls | Market and factory verify. One complete run with all controls is missing | core-create |
| `gas`: the final packages of the market, the factory and 3pool are measured, and no frame exceeds its bound | Waits for the two rows above. The token and Allocation are measured | core-gas |

## The candidate

| Demand | State | Who |
| --- | --- | --- |
| Decision to freeze the compiler and the verifier | After the last milestone. Any later fix starts a new candidate | Lead |
| All suites of `beta_ci.py jobs --candidate` pass on one clean commit | Never done. See the table below | core-release |
| `reentrancy` passes every time | Lender was rejected at 7c5e8acd and 81f0fd01 and verified at 9c3d93c8: the search depended on the numbering of names. The repair is in f264628b. Since then three complete runs passed all 96 checks, at 05b4e01f, 58fd1ca17 and db163ef9. The lead decides whether that is enough | core-order, core-release |
| No ready milestone falls back | Nobody noticed when `reentrancy` failed at 7c5e8acd. Every merge that changes the engine needs at least the first check of every ready milestone | Lead decides, core-release can run it |
| No job takes more than six hours | The long milestones are divided into jobs. How many they need is a guess until their time on four processors is known | core-create measures, core-release |
| The workflow passes on GitHub | Not started there with this version, since that needs a push. The last run on `main`, at ea20d2d4, failed in two suites of the old profiles, which are no longer part of the beta | Owner allows the push, core-release |
| `summary` accepts all reports | After the complete run | core-release |

## Unseen projects

| Demand | State | Who |
| --- | --- | --- |
| The runner accepts the [rehearsal pair](../tests/core/round) with the frozen archive, and rejects it after a change to one expected result | Possible as soon as there is a candidate | core-release |
| An author who has not seen the engine writes a vault and a lending market | Nobody has been asked | **Owner** |
| The author agrees to publication under the MIT licence | With the row above | **Owner** |
| The freeze, the archive and the author's digests are recorded where neither side can change them | Needs a public place | **Owner** |
| Somebody who did not write the engine reviews the projects and signs the result | Nobody has been asked | **Owner** |
| Both projects build, verify and give the expected results, unchanged | After all of this | core-release runs it |

## Publishing

| Demand | State | Who |
| --- | --- | --- |
| The documentation describes the candidate, and its "pending" notes match | Kept up to date. The last pass is on the candidate | core-release |
| The [notes](../BETA.1.md) have numbers from the candidate only | Draft. Its last section names the run behind each number and what is open | core-release |
| Losses of gas stand next to the gains | In the draft for the token and Allocation. The market and 3pool are missing | core-gas, core-release |
| The [website](../website/README.md) describes the beta | Rewritten for one engine. The front page now shows the gas of the token with its losses, and the price of a share instead of the round trip through a Stable pool. A push to `main` publishes it | **Owner** approves the front page |
| The version changes in one commit: `package.json`, the release page, the archive names in the guides | Waits for the version number. The placeholder is 0.1.0-beta.1 | **Owner** names it, core-release |
| Archive, summary and notes are published, and the commit is tagged | | **Owner** |

## Suites that ran on a clean machine

A container with Ubuntu 24.04 and four processors runs the steps of the [workflow](../.github/workflows/beta.yml) exactly. A suite counts for the release only on the candidate. All of these ran before the profiles of alpha.3 left the beta and before the engine was compiled once for all jobs, so they have to be repeated.

| Suite | Commit | Result |
| --- | --- | --- |
| `archive` | 0a67db2c, eebc87b5 | Passes, with the earlier and larger archive |
| `core-limits` | ea5aae98 | Passes |
| `core-backend` | 2015fbbf | Passes |
| `spec-properties` | 7c5e8acd | Passes |
| `spec-upgrades` | 46049430 | Passes |
| `core-small` | 5c0a7254 | Passes in 25 min |
| `core-library` | 1f0710f9 | Passes in 28 min |
| `core-faults` | 5c0a7254 | Fails at the 5th of 13 tests: the factory of Uniswap V1 was rejected for a loop that it does not have. Repaired in 017586d5. The repaired test passes on a development machine, and the last eight passed on a server. To be repeated here |
| `core-examples` | 5c0a7254 | Fails after 8 min: 13 differences in 1,340 calls. Ten of them are faults of the test, for which core-upgrade has a repair. Three contracts lack an example call |
| `spec-claims`, `core-corpus` | | Pass on the development machines, not run in a container |
| `round`, the other milestones | | Not run on a clean machine |
