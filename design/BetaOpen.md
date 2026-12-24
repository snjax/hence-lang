# What the beta still needs

Everything that [BETA.md](../BETA.md) demands for the release and that is not there yet, as of 24 December 2026. The names in the last column are the development streams. "Owner" is the owner of the project, who alone decides about publishing.

## The engine

| Demand | State | Who |
| --- | --- | --- |
| `three-pool` passes with its controls | No verdict about the whole pool yet. Token and CurveLP verify | core-paths, core-upgrade |
| `uniswap-v1` passes with its controls | Market and factory verify. One complete run with all controls is missing | core-create |
| `gas`: the final packages of the market, the factory and 3pool are measured, and no frame exceeds its bound | Waits for the two rows above. The token and Allocation are measured | core-gas |
| `gas`: a field that an invariant determines is not stored | Listed as missing in the [milestone file](../tests/core/milestones.json), which keeps the milestone closed. Do it, or decide that the beta goes without it and publishes the loss of 39,262 gas | core-storage, or the lead decides |

## The candidate

| Demand | State | Who |
| --- | --- | --- |
| Decision to freeze the compiler and the verifier | After the last milestone. Any later fix starts a new candidate | Lead |
| `hence` uses Core without `--engine` | Done on the branch `beta/core-default`, to be merged at the freeze | core-release, lead |
| All 50 suites pass on one clean commit | Never done with Core in the tree. See the table below | core-release |
| No ready milestone falls back | `reentrancy` failed between 7c5e8acd and 392595d5 and nobody noticed. Every merge that changes the engine needs at least the first check of every ready milestone | Lead decides, core-release can run it |
| No job takes more than six hours | The long milestones are divided into jobs. How many they need is a guess until their time on four processors is known | core-create measures, core-release |
| The workflow passes on GitHub | Not started there with this version, since that needs a push. The last run on `main`, at ea20d2d4, failed in `compiler` and `cancun`. Both causes are repaired | Owner allows the push, core-release |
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
| The version changes in one commit: `package.json`, the release page, the archive names in the guides | Waits for the version number. The placeholder is 0.1.0-beta.1 | **Owner** names it, core-release |
| Archive, summary and notes are published, and the commit is tagged | | **Owner** |

## Suites that ran on a clean machine

A container with Ubuntu 24.04 and four processors runs the steps of the [workflow](../.github/workflows/beta.yml) exactly. A suite counts for the release only on the candidate.

| Suite | Commit | Result |
| --- | --- | --- |
| `archive` | 0a67db2c, and eebc87b5 with Core as the default | Passes |
| `properties` | 0a67db2c | Passes |
| `protocols` | ea5aae98 | Passes |
| `core-limits` | ea5aae98 | Passes |
| `core-backend` | 2015fbbf | Passes |
| `spec-properties` | 7c5e8acd | Passes |
| `spec-upgrades` | 46049430 | Passes |
| `core-library` | 0a67db2c | 27 of 38 steps pass. Then the comparison of the EVM model with Anvil failed. The fault was in the test and is repaired in cd030937. The repetition at 9c3d93c8 is running |
| `compiler` | 46049430, d465e639 | Failed in two outdated tests, which are repaired in d465e639 and 9c5185be. The repetition at 9c3d93c8 is in the queue |
| `engine` | d465e639 | Passes |
| `linked`, `cancun`, `cancun-market`, `cancun-programs`, `gas` | d465e639 | Running or in the queue |
| `spec-claims`, `core-corpus` | | Pass on the development machines, not run in a container |
| The other milestones, the four Stable suites, `holdouts`, `holdouts-third` | | Not run on a clean machine |
