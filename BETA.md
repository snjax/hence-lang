# Hence beta plan

The beta has one engine. A developer writes a protocol as mathematics in `.hence`. The compiler finds an implementation, and Lean checks one theorem about the exact creation and runtime bytes. [design/Core.md](design/Core.md) is the binding contract for that engine. This page says what must pass before a release.

**Status.** All eleven Core milestones have passed on commit `533e1899a`, together with all their negative controls. The engine of this release is a later one. Its full check is in the text of the [release on GitHub](https://github.com/snjax/hence-lang/releases), and the [notes](BETA.1.md#where-the-numbers-come-from) list the runs before it. Among them are two whole protocols, [Uniswap V1](examples/core/uniswap/Exchange.hence) with its factory and [3pool](examples/core/ThreePool.hence) with its LP token. **3pool is proved with the tokens of this repository, not with DAI, USDC and USDT:** its theorem holds only if all three coins were created with the package of our [Token](examples/fixed/Token.hence). **The [independent round](BETA.1.md#independent-round) has failed:** Hence refused both contracts of a new author, although both specifications are right. It had also refused the two sealed pairs before. After repairs these two verified on `533e1899a`. The last pair was refused again on `108c356be`, and it has not been tried on this release.

## Acceptance test

Give an engineer the installed CLI and a new DeFi specification. They change its economics, build it, prove a property of the model and verify the deployment independently. They need no compiler patch, no Lean proof about their contract and no knowledge of internal profiles.

## What every Core certificate must say

For these bytes and every caller, input, gas budget and call history, the behavior is the one the specification requires, as long as the certified callees and the assumptions are as stated, and except with a stated probability over the hash oracle.

| Requirement | Consequence for a release |
| --- | --- |
| Explicit gas bound | Every method and the constructor have a proved bound that fits a transaction limit, 16,777,216 gas by default (EIP-7825). A package without one does not verify. |
| No undeclared reverts | A request reverts only where the specification fails, where the ABI rejects it or when gas is short. `hence explain` lists every condition, including implicit ones. |
| Convergence | A runtime check of a solver result does not replace a proof that the solver returns the solution. |
| Storage | The theorem holds for every hash function without a collision among the queried preimages. The probability of a collision has a proved bound in the random oracle model. No certificate assumes separated keys. |
| Representable values | If a reachable value may not fit, the build fails and says which one. The compiler never adds a restriction. |
| One mechanism | No rule depends on a contract, method or field name. |

The [trust assumptions](docs/trust.md#core-engine) list what a reader still has to believe.

## Milestones

A milestone passes when its row in [tests/core/milestones.json](tests/core/milestones.json) is marked ready and the [Core suite](untrusted/core_suite.py) accepts it together with its negative controls.

| Milestone | Specification | What it must show | Status |
| --- | --- | --- | --- |
| `limits` | [Limits.hence](examples/auto/Limits.hence) | A local contract goes through the whole engine | Passes |
| `token` | [Token.hence](examples/fixed/Token.hence), unchanged | Hashed allowances without a separation premise, no extra revert and lower gas than the indexed build | Passes |
| `slice` | [Exchange.hence](examples/core/Exchange.hence), one 3pool `exchange` with two tokens from the package of `Token.hence` | The curve is given as an equation. Every admitted exchange succeeds with the correct payout. A failed second transfer rolls everything back | Passes |
| `three-pool` | [ThreePool.hence](examples/core/ThreePool.hence) and its LP token [CurveLP.hence](examples/core/CurveLP.hence) | All methods, entirely in `.hence`. The three coins and the LP token come from the packages of [Token](examples/fixed/Token.hence) and CurveLP | Passes |
| `uniswap-v1` | Uniswap V1 [exchange](examples/core/uniswap/Exchange.hence) and [factory](examples/core/uniswap/Factory.hence) | All methods, entirely in `.hence` | Passes |
| `external` | One [shop](examples/core/external/Shop.hence), three kinds of callee: known [by its ABI](examples/core/external/OpenShop.hence), [by an assumption](examples/core/external/TrustingShop.hence) and [verified](examples/core/external/BoundShop.hence) | The callee is known by its ABI, by stated behavior or by verified bytecode. The certificate lists exactly the assumptions it uses | Passes |
| `libraries` | [Pot.hence](examples/core/Pot.hence), one source with two placements | Shared mathematics inline and in a separate contract, under the same theorem | Passes |
| `upgrade` | [Savings.hence](examples/core/upgrade/Savings.hence), its [second version](examples/core/upgrade/SavingsV2.hence) and a migration | Shared observations survive from every reachable state. Only the declared authority can upgrade, once | Passes |
| `reentrancy` | [Lender.hence](examples/core/Lender.hence), a flash loan that can only be repaid while it is open, and [NestedOffer.hence](tests/core/small/NestedOffer.hence), where an entry allowed during a call makes a call itself | Every nested history is covered. Other entries revert, and no view shows an intermediate state | Passes |
| `property` | [ShareLedger.hence](examples/auto/ShareLedger.hence), its [properties](examples/core/properties/ShareLedger.hence) and three implementations | The properties are proved once from the source and hold for the bytecode of every package | Passes |
| `gas` | The contracts above and [Allocation.hence](examples/auto/Allocation.hence) | Measured against solc, Solar and Lithe. The factory has no reference. No measured frame exceeds its certified bound | Passes |

A pending milestone has its specifications, expected reverts and negative controls, and the engine does not pass all of them. The [milestone file](tests/core/milestones.json) holds the acceptance criteria and lists what is still missing. The last six come from the [release criteria](TASK.md#release-criteria).

"Entirely in `.hence`" excludes Lean definitions of the protocol's mathematics.

A [separate check](untrusted/core_cases.py) keeps the expectations honest before the engine can run a case. For every expected kind of revert there is a recorded call that fails for this reason, and every edited source has a call that it answers differently. If the specification alone cannot exclude a kind that never occurs, the case has to give the mathematical reason.

The suite checks each case as follows. It builds the package, moves it to another directory and verifies it again. Both reports must match apart from the list of solver answers, name the hashes of the actual files, bind the exact bytes of every callee, list only the premises that the case expects, stay within the block gas limit and give exactly the expected kinds of revert. It then requires a rejection of each of these changes:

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

After the last milestone the compiler and verifier are frozen. A separate author who has not seen the engine writes two projects from the public documentation: a share vault and a collateralized lending market. Both must build and verify with the installed CLI, unchanged. The author starts from this [brief](docs/pair-brief.md), and the operator follows the [recorded procedure](docs/pair-round.md). Any fix to the engine needs a new freeze and a new pair. The pairs used so far are regressions now and cannot show generality.

**No round has passed so far.** Hence refused all three sealed pairs on their first run, the last one on 25 December 2026. The [notes](BETA.1.md#independent-round) say what happened. The next one needs a new author and a new pair.

## Release gates

All suites must pass on one clean commit. The installed checks must use one npm archive.

| Suites | What they check |
| --- | --- |
| `core-limits`, `core-token` and at least one more for each milestone | The milestone and its negative controls. Fails while the milestone is pending. GitHub ends a job after six hours, so the longest milestones are divided: `core-slice-packages` builds and verifies the packages of the milestone, then `core-slice-1` to `core-slice-4` take them from there and share all checks. The complete proof of 3pool is one process. The jobs `core-three-pool-packages` and `core-three-pool-1` contain it and allow five hours for one command, all others allow three. On four processors of our own machine they took 74 and 65 minutes, on the commit `108c356be`. They were never run on GitHub itself. Every job can be started again alone. `core-gas` takes the packages of the market and of 3pool from their jobs. It [measures](bench/core_packages.py) the token, Allocation, the Uniswap V1 market and 3pool against solc, Solar and Lithe, and the factory of the market without a reference. The token and Allocation run with exactly their certified gas. The others call further contracts, so the trace of each frame is compared with its bound |
| `core-library` | Every module under `Hence/Core` builds with the three standard axioms only. The solver bounds hold on exact integer runs. The [EVM model](tests/core/machine/test_model.py) agrees with Anvil on random programs. It refuses exactly the instructions that [trust.md](docs/trust.md#instructions-outside-of-the-model) names, and at least three quarters of the random programs are compared. No package with one [altered instruction](untrusted/core_mutants.py) is proved if random calls find a difference to the original. The job fails if more than a quarter of these checks have no answer, or if fewer than two fifths are decided by what the altered code does. The [programs that only count](scripts/test_core_counts.py) notice a planted loss. The runner of the independent round replays its rehearsal pair |
| `core-first`, `core-first-1` to `core-first-3` | The unaltered contracts of every ready milestone build with a proof, and their properties are proved. The other three jobs divide the paths of the contracts that take long, except for 3pool, which only the check of a release proves. These jobs have no negative controls and do not verify the packages again, so they decide about no milestone. They show early that a change broke one |
| `core-small-1`, `core-small-2` | The [smallest contracts](tests/core/small) that show one step of the engine do what their first line says. Their reports list no reason to revert that is not [stored](tests/core/listed.json). Each job has half of them |
| `core-formulas` | The [usual formulas](tests/core/formulas) for fees, shares, interest and prices that are marked `VERIFIED` verify, also with the stored reasons to revert. The [report](scripts/test_core_trust.py) takes over nothing from a package, and its [example calls](scripts/test_core_shown.py) are run again |
| `core-faults` | Packages with a wrong statement, price, key, length or hint are rejected. This includes [paths that go on as one](scripts/test_core_joins.py), [keys that come from the storage](scripts/test_core_keys.py), [long divisions](scripts/test_core_division.py) and [certified callees](scripts/test_core_callees.py) |
| `core-shared` | Functions with several callers and equal external calls share their code. A [fault in the shared part](scripts/test_core_shared.py) is found in every method that uses it |
| `core-reasons` | [Which reasons to revert](untrusted/core_reasons.py) the report of the whole 3pool lists, compared with the recorded calls. Too long for every push |
| `core-corpus` | The engine proves [115 smaller specifications](scripts/core_corpus.py) without help, except for two that the compiler refuses. A source that gets less far than its [stored result](tests/core/corpus.json) fails the job, and a new proof is reported |
| `core-unseen-1`, `core-unseen-2` | [Contracts written from the guide alone](tests/core/unseen/README.md), and small contracts for each cause of their failures, do what is recorded, no better and no worse. A method that has lost its successful call is only printed. Too long for every push |
| `spec-properties`, `spec-upgrades` | True properties are proved and false ones stay open. Faulty declarations of an upgrade are refused |
| `spec-claims` | Each [invariant of the examples](tests/core/spec/test_claims.py), tried as a property of the other rules, gets its [recorded result](tests/core/spec/claims.json) or a better one. Too long for every push, which only compares the list with the sources |
| `core-chain` | [Plays the example calls](scripts/test_core_examples.py) of every contract that compiles, on Anvil with exactly the promised gas. What the calls return, the calls to other contracts, the events, the ether and the whole storage are those of the specification. The comparison also has to notice altered bytecode of every contract. Then [real packages call each other](untrusted/core_worlds.py): pools and markets trade tokens, and a refusal of any of them leaves everything unchanged |
| `core-backend` | Specifications, their Core bytecode and an independent interpreter agree on random calls. The pool specifications are compared with the historical arithmetic, and refuse no call that brought more than ten units of 10^-18 there. No method of a milestone needs over 2 % more gas than [stored](tests/core/prices.json) |
| `archive` | The npm archive and an offline installation. Every file in it is one of the checkout or of the [pinned downloads](npm/pack.sh), and [none is missing](untrusted/test_archive.py). The [test](npm/test.sh) then builds, verifies and proves through the `hence` command alone, also after a change to the economics of a contract |
| `round` | The same archive builds and verifies the two [rehearsal projects](tests/core/round), and Anvil replays their expected results. One wrong expected result is noticed, and so is an archive from another state of the checkout |

Run one suite with `python3 -B untrusted/beta_ci.py SUITE`. Each suite is a separate job. On GitHub one job compiles the engine, and the others start with its result. For a push or a pull request this engine may come from an earlier run with the same sources, toolchain and manifest. For a release and in the nightly run it is compiled from nothing, and `archive` always compiles its own. Run `archive` before `round`, in the same checkout. `python3 -B untrusted/beta_ci.py jobs --candidate` prints the full list.

`python3 -B scripts/core_native.py` compiles the engine and a library of its tactics, which every suite uses. `untrusted/core_suite.py --milestone ID --part K/N` runs every N-th check of a milestone, so that several machines can share it. Before that, `--milestone ID --build --packages DIR` can build and verify the unaltered packages once, and `--part K/N --packages DIR` takes them from there. A release accepts the parts of a milestone only together, from one commit, from the same list of checks and for the same packages. All of them need the solvers in [requirements-solvers.txt](requirements-solvers.txt). They stop without them, and name the [command](scripts/core_solvers.py) that installs them.

After a change to a tactic, `python3 -B untrusted/core_costs.py --jobs 4` compares the work for some paths with the [stored numbers](tests/core/costs.json). A rule can make a path several times dearer while it is still proved, and no suite notices this. The command names every path whose work changed by more than a fifth. It fails if one takes more than twice the work or is open. The numbers are heartbeats, so they do not depend on the machine. `--long` adds the hard paths, which take minutes. If a change is worth its cost, store the new numbers with `--write`.

A [workflow run](.github/workflows/beta.yml) on a push covers `core-first` with its three parts, `core-library`, `core-small-1`, `core-small-2`, `core-formulas`, `core-faults`, `core-shared`, `core-backend`, `core-chain`, `core-corpus`, `spec-properties`, `spec-upgrades`, `archive` and the ready Core milestones, of a divided one only its packages and one part. A nightly run covers every suite but those of the milestones that are not ready, and of `three-pool`: its complete proof is one process and needs a machine with many threads, so only the check of a release has it. Starting the workflow by hand runs every suite and then reconciles the reports.

```sh unrun
python3 -B untrusted/beta_ci.py summary
```

The summary requires a report from every suite, the same clean commit at the start and end of each run, the exact commands, successful exits, matching log digests, all parts of the divided milestones about the same packages, and one archive digest. For reports from several checkouts, pass the JSON paths. Keep the logs next to them and the archive one directory above. The summary checks that the evidence is consistent. It does not authenticate the machine that produced it.

## Before publishing

1. The Core milestones and the unseen projects pass on the commit of the release. **0.1.0-beta.1 does not meet the second part:** the independent round has failed. A release that misses a condition needs an explicit decision of the owner.
2. `summary` accepts all reports, and its output is published with the archive.
3. The documentation describes this commit. Its "pending" notes match what the commit passes.
4. Gas losses against other compilers are published next to the gains.
5. The version changes in one commit: `package.json`, the release page whose title must match it, and the archive names in the installation guides.

## Outside the beta

Packages, options and sources of alpha.3, other forks and chains, a smaller trusted base, reconstruction of solver proofs in the kernel, an independent audit and equivalence to the historical deployments. [TASK.md](TASK.md) defers solver trust until after the first release.
