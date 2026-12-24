# Moving to the beta

The beta is not released. In development eight of the eleven milestones of its [engine](../design/Core.md) pass: a set of limits, a token, one exchange of 3pool with its curve, a share ledger with properties that are proved from its source, shops that ask other contracts for a price, mathematics in a library, a contract that is upgraded to a second version, and a flash loan that is repaid while the call to the borrower still runs. Each run also rejected every faulty package, at least 19 for each contract. This page says what changes for a user of alpha.3, and what you can do to need few changes. Follow the [milestones](../BETA.md#milestones) for progress.

## What changes for a user of alpha.3

**The same command now runs another engine.** `hence build Token.hence out` uses Core and no longer chooses a profile. If Core can read your source, you get a new package: other bytecode, another storage layout, a gas bound for every method and a list of all reasons to revert. The code can be larger. Allocation has 185 bytes instead of 78, because Core stores a balance that the invariant determines. If Core cannot read the source, does not know an option or gets a package of alpha.3, it stops and names the option. Add `--engine alpha`, and the command does what it did in alpha.3. A script that already names a profile needs no change. `certify`, `link`, `upgrade` and `demo` work as before.

Of the 150 older examples in this repository, Core reads 74 unchanged. [core_migrate.py](../scripts/core_migrate.py) converts others if only names change.

## What you can do now

1. **Keep the approved source.** Every package is rebuilt from its `.hence` file. A package made by one engine is not meant to verify with another.
2. **Name the profile in scripts.** Write `hence build Token.hence out --engine auto` if you want to stay with it. This works in alpha.3 and in the beta, while `--engine alpha` exists only in the beta.
3. **Prefer `.hence` over Lean.** Contracts written in Lean for the Fixed profile have no automatic conversion.
4. **Write equations, not algorithms.** `let q = max ? { q * price <= budget }` describes a result. An iteration limit or a starting guess describes one way to compute it, and the beta language has neither.
5. **State only limits that belong to the protocol.** Do not add a cap to make a proof easier unless users should see it. If a total really has a limit, declare it.
6. **Treat alpha deployments as trials.** The storage layouts differ, so do not plan to replace the code behind an alpha contract with a beta build.

## How general the engine is

[core_corpus.py](../scripts/core_corpus.py) compiles each specification of a list and lets the engine prove its runtime code without any help. The last run on 24 December 2026, at 7c5e8acd and d465e639, gave:

| Specifications | Proved | Not proved |
| --- | --- | --- |
| The token and [examples/auto](../examples/auto) | 38 of 39 | The compiler refuses one, because a number in its state can outgrow a storage word |
| Older examples [converted](../examples/core/migrated) to the new language | 23 of 25 | Two are refused for the same reason |

The time limit was 60 seconds for each proof. These proofs leave out the constructor and the list of reverts. A milestone needs the full certificate.

## Differences

The [Core language](core-language.md) page describes the source format of the beta.

| Topic | Alpha.3 | Beta |
| --- | --- | --- |
| Engine | Chosen from about twenty profiles | One engine. The profiles need `--engine alpha` or their name |
| Approvals in `Token.hence` | Indexed build: a new spender can be refused when all IDs are taken. Account book: histories assume separated keys | Neither the refusal nor the assumption. A proved bound on hash collisions |
| Gas | `--qualify` or `--gas` on request | Every build proves a bound within the transaction gas limit |
| Reverts | For Auto, `explain` lists guards and implicit arithmetic conditions. Other profiles print less | `explain` lists every condition of every method in one format, with source lines |
| Can a method succeed? | `--cover` or `--qualify` on request | Every report shows a creation that succeeds and a successful call of each method, or `null` if the search found none |
| Iterative formulas | `solver`, `prepared` and `pipeline` sources with a limit and a tolerance | An equation in the source. The compiler proves that its own search finds the solution |
| Unrepresentable values | The build fails, sometimes with an example | The build fails and shows a reachable state |
| Trust | Kernel by default, `--trust` for more | A certificate may rest on native evaluation and on answers of Z3 and cvc5. The report of each package names them under `native` and `solvers`. See the [trust assumptions](trust.md#core-engine) |

## Spelling

`UInt` is the number type. Older sources with `Nat` still parse in alpha.3 and mean the same. Use `UInt` in new files.

Core has no `pure`, `formula` or iteration limits, and it writes ABI types in a section of their own. From a checkout of the repository, `python3 scripts/core_migrate.py OUT FILE.hence` writes a converted copy to the folder `OUT` if only such names change. Otherwise it says what you have to decide. [Sources of the older engines](../examples/core/README.md#sources-of-the-older-engines) lists the usual reasons.

For the step from alpha.2 to alpha.3, see the [alpha release notes](alpha.md#upgrading-from-alpha2).
