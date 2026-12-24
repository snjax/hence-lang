# State of the beta

The beta is not released. This page says what the engine does today. The [plan](../BETA.md) says what a release needs, and has the [state of each milestone](../BETA.md#milestones).

These contracts verify, and every faulty variant of them was rejected, at least 20 for each contract:

* tables of allowances and a token, for any number of spenders,
* one exchange of 3pool with two verified tokens, where the curve is an equation,
* shops that ask other contracts for a price,
* a flash loan during which the contract allows chosen methods and no others,
* a contract with its mathematics in a library,
* a contract that is upgraded to a second version,
* a share ledger with properties that are proved from its source.

The market of Uniswap V1 with all its methods and the factory that creates it verify too. Their complete test is not finished. Of 3pool, the LP token verifies and the pool does not yet.

## How general the engine is

[core_corpus.py](../scripts/core_corpus.py) compiles each specification of a list and lets the engine prove its runtime code without any help. The last run on 24 December 2026, at db163ef9, gave:

| Specifications | Proved | Not proved |
| --- | --- | --- |
| The token and [examples/auto](../examples/auto) | 38 of 39 | The compiler refuses one, because a number in its state can outgrow a storage word |
| [More examples](../examples/core/migrated) | 23 of 25 | Two are refused for the same reason |

The time limit was 150 seconds for each proof. These proofs leave out the constructor and the list of reverts. A milestone needs the full certificate.

Twelve more contracts were [written from the guide alone](../tests/core/unseen/README.md), among them a vault, a loan, an auction and a multi-signature wallet. On the first run three of them verified. The failures were then repaired in the engine, with small examples and not for these contracts. Now all twelve verify. Four of them do so after a few lines were changed that the language refused, and the loan only with a limit for block times (`--clock 64`).

Since those twelve are no longer unseen, [eight more](../tests/core/unseen/README.md#second-set) were written in the same way, among them a timelock, a lottery, a subscription and an escrow with a judge. **Four of the eight verified on the first run.** The language refused the other four, for two gaps that are closed now. Since then all eight verify, with unchanged sources and without a change to the prover.

## What to expect

* **Write equations, not algorithms.** `let q = max ? { q * price <= budget }` describes a result. The language has no loops, no iteration limits and no starting guesses.
* **State only limits that belong to the protocol.** Do not add a cap to make a proof easier unless users should see it. If a total really has a limit, declare it.
* **Treat deployments as trials.** The language, the packages and the storage layouts can still change without a way to convert them.
