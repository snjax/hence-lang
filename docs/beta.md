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

[core_corpus.py](../scripts/core_corpus.py) compiles each specification of a list and lets the engine prove its runtime code without any help. The list has all [examples](../examples) outside of `examples/core`, and the specifications in `tests/auto` and `tests/formula`. In the last run, on 24 December 2026, it proved 107 of 115:

| Not proved | Reason |
| --- | --- |
| [WideBid](../examples/auto/WideBid.hence), [ExactOut](../examples/auto/curves/ExactOut.hence) | The compiler refuses them, because a number can outgrow a storage word |
| [Boundary](../examples/auto/curves/Boundary.hence), [ProductBand](../examples/auto/curves/ProductBand.hence), [Rate](../examples/auto/curves/Rate.hence), [StoredBand](../examples/auto/curves/StoredBand.hence) | One or two conditions stay open |
| [Join](../examples/auto/curves/Join.hence) | No answer in 120 seconds. With more time four conditions stay open |
| [Pool](../examples/pools/Pool.hence) | No answer in 120 seconds. `hence build` verifies it in about 7 minutes |

Six of the specifications were written [from the guide of alpha.3, without running Hence](../tests/auto), as a test of the engine before this one. All six are proved. These proofs leave out the constructor and the list of reverts. A milestone needs the full certificate.

Twelve more contracts were [written from the guide alone](../tests/core/unseen/README.md), among them a vault, a loan, an auction and a multi-signature wallet. On the first run three of them verified. The failures were then repaired in the engine, with small examples and not for these contracts. Now all twelve verify, four of them after a few lines were changed that the language refused.

Then eight more kinds of contracts were written from the guide alone. On the first run four of them verified. The reader refused the other four, each with the line and the reason. After two repairs of the reader all eight verify, and their sources did not change. Four more were written for shares, rewards and fees, where the engine had needed most repairs. Two of them verified on the first run, and after repairs all four do. For your own contract the first runs are the better guide: 3 of 12, 4 of 8 and 2 of 4. Their author also works on the engine, so you may meet more gaps than these runs did.

## What to expect

* **Write equations, not algorithms.** `let q = max ? { q * price <= budget }` describes a result. The language has no loops, no iteration limits and no starting guesses.
* **State only limits that belong to the protocol.** Do not add a cap to make a proof easier unless users should see it. If a total really has a limit, declare it.
* **Treat deployments as trials.** The language, the packages and the storage layouts can still change without a way to convert them.
