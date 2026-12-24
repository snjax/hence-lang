# Hence beta plan

The beta has one engine. A developer writes a protocol as mathematics in `.hence`. The compiler finds an implementation, and Lean checks one theorem about the exact creation and runtime bytes. [design/Core.md](design/Core.md) is the binding contract for that engine. This page says what must pass before a release.

**Status.** Seven of eleven Core milestones pass in development, `limits`, `token`, `slice`, `external`, `libraries`, `upgrade` and `property`, together with all their negative controls. `reentrancy` has passed as well, but its valid contract [Lender](examples/core/Lender.hence) is sometimes rejected: the search for a proof still depends on the numbering of internal names. No wrong contract is accepted by this. [Allocation](examples/auto/Allocation.hence), a contract of another milestone, also passes with its controls. All 34 methods of the Uniswap V1 [market](examples/core/uniswap/Exchange.hence) verify as well, and all 242 altered versions of the market and its factory were rejected. The complete run of that milestone is still missing. The LP token of 3pool, [CurveLP](examples/core/CurveLP.hence), verifies. Its milestone needs the pool as well. The released version is [alpha.3](docs/alpha.md), and its profiles remain available. The [evidence collected for those profiles](design/legacy-evidence.md) is kept separately and does not count toward the Core milestones.

## Acceptance test

Give an engineer the installed CLI and a new DeFi specification. They change its economics, build it, prove a property of the model and verify the deployment independently. They need no compiler patch, no Lean proof about their contract and no knowledge of internal profiles.

## What every Core certificate must say

For these bytes and every caller, input, gas budget and call history, the behavior is the one the specification requires, except with a stated probability over the hash oracle.

| Requirement | Consequence for a release |
| --- | --- |
| Explicit gas bound | Every method and the constructor have a proved bound that fits a transaction limit, 16,777,216 gas by default (EIP-7825). A package without one does not verify. |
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
| `limits` | [Limits.hence](examples/auto/Limits.hence) | A local contract goes through the whole engine | Passes |
| `token` | [Token.hence](examples/fixed/Token.hence), unchanged | Hashed allowances without a separation premise, no extra revert and lower gas than the indexed build | Passes |
| `slice` | [Exchange.hence](examples/core/Exchange.hence), one 3pool `exchange` with two verified tokens | The curve is given as an equation. Every admitted exchange succeeds with the correct payout. A failed second transfer rolls everything back | Passes |
| `three-pool` | [ThreePool.hence](examples/core/ThreePool.hence) and its LP token [CurveLP.hence](examples/core/CurveLP.hence) | All methods, entirely in `.hence` | Pending |
| `uniswap-v1` | Uniswap V1 [exchange](examples/core/uniswap/Exchange.hence) and [factory](examples/core/uniswap/Factory.hence) | All methods, entirely in `.hence` | Pending |
| `external` | One [shop](examples/core/external/Shop.hence), three kinds of callee: known [by its ABI](examples/core/external/OpenShop.hence), [by an assumption](examples/core/external/TrustingShop.hence) and [verified](examples/core/external/BoundShop.hence) | The callee is known by its ABI, by stated behavior or by verified bytecode. The certificate lists exactly the assumptions it uses | Passes |
| `libraries` | [Pot.hence](examples/core/Pot.hence), one source with two placements | Shared mathematics inline and in a separate contract, under the same theorem | Passes |
| `upgrade` | [Savings.hence](examples/core/upgrade/Savings.hence), its [second version](examples/core/upgrade/SavingsV2.hence) and a migration | Shared observations survive from every reachable state. Only the declared authority can upgrade, once | Passes |
| `reentrancy` | [Lender.hence](examples/core/Lender.hence), a flash loan that can only be repaid while it is open, and [NestedOffer.hence](tests/core/small/NestedOffer.hence), where an entry allowed during a call makes a call itself | Every nested history is covered. Other entries revert, and no view shows an intermediate state | Passes |
| `property` | [ShareLedger.hence](examples/auto/ShareLedger.hence), its [properties](examples/core/properties/ShareLedger.hence) and three implementations | The properties are proved once from the source and hold for the bytecode of every package | Passes |
| `gas` | The contracts above and [Allocation.hence](examples/auto/Allocation.hence) | Measured against solc, Solar and Lithe. No measured frame exceeds its certified bound | Pending |

A pending milestone has its specifications, expected reverts and negative controls, and the engine does not pass all of them. The [milestone file](tests/core/milestones.json) holds the acceptance criteria and lists, for each part of the engine, what is still missing. The last six come from the [release criteria](TASK.md#release-criteria). Today the legacy profiles cover parts of them for specific examples: [library placement](scripts/test_placement.py), [migrations](scripts/test_bounded_upgrade.py), [published state](scripts/test_publication.py), [flash loans](scripts/test_land_flash.py), [properties](untrusted/property_pairs.py) and the `gas` suite.

"Entirely in `.hence`" excludes Lean definitions of the protocol's mathematics. The historical ThreePool profile still has some, so its package does not satisfy the milestone.

A [separate check](untrusted/core_cases.py) keeps the expectations honest before the engine can run a case. For every expected kind of revert there is a recorded call that fails for this reason, and every edited source has a call that it answers differently. If the specification alone cannot exclude a kind that never occurs, the case has to give the mathematical reason.

The suite checks each case as follows. It builds the package, moves it to another directory and verifies it again. Both reports must match, name the hashes of the actual files, bind the exact bytes of every callee, list only the premises that the case expects, stay within the block gas limit and give exactly the expected kinds of revert. It then requires a rejection of each of these changes:

* the whole runtime, one method or the constructor always reverts, hits an invalid opcode or, for the runtime, stops at once
* the package comes from a source that also refuses one input value
* the source changes, or an opcode changes in both images
* a claimed gas bound is lower than the storage accesses it must pay for, or the transaction gas limit leaves no room for a stated bound
* the runtime ignores that an external call failed
* the runtime tests no lock, takes or releases it at the wrong time, or leaves other methods open during a call
* the runtime differs from the installed code, or the hints are missing
* a verified callee is missing, always reverts or does not match its source
* a contract that the case creates always reverts or hits an invalid opcode
* the library of a package stops, reverts, computes something else, is missing or stands at another address
* a claim about all histories is false, or the source no longer supports it

The size of a proof is given in **conditions**. A path runs through the bytecode from an entry, or from a cut where the walk goes on, to the next end: a return, a revert, the arrival at the head of a loop or at a place where paths meet, or the end of a round. Each end is one condition that Lean has to prove. What several paths owe at the loops and joins of a function that they share is proved once. `python3 -B scripts/core_conditions.py SOURCE` counts them without proving any. The field `paths` in the gas claims is another number, which only says how many paths the compiler walks to find the most gas.

A case can also name other build options, such as a library for shared mathematics or another optimization target. Each option gives another package of the same source, which has to meet the same expectations with other bytes.

An altered image keeps correct hashes in its hints, and the rejection must name an open condition in the altered method. A crash, an unsupported construct or a stale hash does not count as a rejection.

## Unseen projects

After the last milestone the compiler and verifier are frozen. A separate author who has not seen the engine writes two projects from the public documentation: a share vault and a collateralized lending market. Both must build and verify with the installed CLI, unchanged. The author starts from this [brief](docs/pair-brief.md), and the operator follows the [recorded procedure](docs/pair-round.md). Any fix to the engine starts a new candidate and needs a new pair. The pairs used so far are regressions now and cannot show generality.

## Release gates

All suites must pass on one clean commit. The installed checks must use one npm archive.

| Suites | What they check |
| --- | --- |
| `core-limits`, `core-token` and at least one more for each milestone | The milestone and its negative controls. Fails while the milestone is pending. GitHub ends a job after six hours, so the longest milestones are divided: `core-slice-1` runs the first check of the case and every fourth control, and so on. `core-gas` also [measures](bench/core_packages.py) the token, Allocation, the Uniswap V1 market and 3pool against solc, Solar and Lithe, and the factory of the market without a reference. The token and Allocation run with exactly their certified gas. The others call further contracts, so the trace of each frame is compared with its bound |
| `core-library` | Every module under `Hence/Core` builds with the three standard axioms only. The [smallest contracts](tests/core/small) that show one step of the engine verify. A package with one [altered instruction](untrusted/core_mutants.py) is rejected, or random calls find no difference to the original. Where paths of a branch go on as one, a [wrong statement, price or side](scripts/test_core_joins.py) is rejected. A record whose key comes from the storage verifies, and [another key](scripts/test_core_keys.py) is rejected. The [EVM model](tests/core/machine/test_model.py) agrees with Anvil on random programs. The solver bounds hold on exact integer runs. The runner of the independent round replays its rehearsal pair |
| `core-corpus` | [Counts the specifications](scripts/core_corpus.py) that the engine proves without help. A report without a threshold |
| `spec-properties`, `spec-upgrades` | True properties are proved and false ones stay open. Faulty declarations of an upgrade are refused |
| `spec-claims` | Each [invariant of the examples](tests/core/spec/test_claims.py), tried as a property of the other rules, gets its [recorded result](tests/core/spec/claims.json) or a better one. Too long for every push, which only compares the list with the sources |
| `core-chain` | [Plays the example calls](scripts/test_core_examples.py) of every contract that compiles, on Anvil with exactly the promised gas. What the calls return, the calls to other contracts, the events, the ether and the whole storage are those of the specification. The comparison also has to notice altered bytecode of every contract |
| `core-backend` | Specifications, their Core bytecode and an independent interpreter agree on random calls. The pool specifications are compared with the historical arithmetic |
| `compiler`, `linked`, `engine` | Regressions of the legacy profiles, linked certificates and package replay |
| `cancun`, `cancun-market`, `cancun-programs` | Execution of the legacy packages on a pinned Anvil |
| `stable-baseline`, `stable-view`, `stable-fees`, `stable-curve` | Proof, replay and execution of eight Stable variants, two per job |
| `gas` | Fresh gas measurements against solc, Solar and Lithe |
| `archive` | The npm archive and an offline installation. From there, Core [builds, verifies and proves](npm/core.sh) through the `hence` command alone |
| `protocols`, `holdouts`, `holdouts-third`, `properties` | The same archive, installed outside the checkout |

Run one suite with `python3 -B untrusted/beta_ci.py SUITE`. Each suite is a separate job and starts from an empty Lake cache. Run `archive` before the four installed suites, in the same checkout. `python3 -B untrusted/beta_ci.py jobs --candidate` prints the full list.

`python3 -B scripts/core_native.py` compiles the engine and a library of its tactics, which every suite uses. `untrusted/core_suite.py --milestone ID --part K/N` runs every N-th check of a milestone, so that several machines can share it. A release accepts the parts of a milestone only together, from one commit and from the same list of checks. All of them need the solvers in [requirements-solvers.txt](requirements-solvers.txt). They stop without them, and name the [command](scripts/core_solvers.py) that installs them.

A [workflow run](.github/workflows/beta.yml) on a push covers `core-library`, `core-backend`, `core-chain`, `core-corpus`, `spec-properties`, `spec-upgrades`, `compiler`, `linked`, `engine`, the three Cancun suites, `archive` and the ready Core milestones, of a divided one only the first part. Starting the workflow by hand runs every suite and then reconciles the reports.

```sh
python3 -B untrusted/beta_ci.py summary
```

The summary requires a report from every suite, the same clean commit at the start and end of each run, the exact commands, successful exits, matching log digests, all parts of the divided milestones and one archive digest. For reports from several checkouts, pass the JSON paths. Keep the logs next to them and the archive one directory above. The summary checks that the evidence is consistent. It does not authenticate the machine that produced it.

The legacy profiles stay in the gates as regressions until Core replaces them. They get fixes but no new features.

## Before publishing

1. The Core milestones and the unseen projects pass on the candidate.
2. It is decided whether `hence build` without `--engine` [chooses Core](design/CoreCLI.md#routing-without---engine). The command already builds, verifies, explains and proves with `--engine core`.
3. `summary` accepts all reports, and its output is published with the archive.
4. The documentation describes the candidate. Its "pending" notes match what the candidate passes.
5. Gas losses against other compilers are published next to the gains.
6. The version changes in one commit: `package.json`, the release page whose title must match it, and the archive names in the installation guides.

## Outside the beta

Other forks and chains, a smaller trusted base, reconstruction of solver proofs in the kernel, an independent audit and equivalence to the historical deployments. [TASK.md](TASK.md) defers solver trust until after the first release.
