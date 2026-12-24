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

How far this carries to a contract that nobody tried before:

| Contracts written from the guide alone | Verified on the first run | Verified now |
| --- | ---: | ---: |
| Twelve common kinds, such as a vault, a loan, an auction and a multi-signature wallet | 3 | 12 |
| Eight more common kinds, such as a lottery, a timelock and a bonding curve | 4 | 8 |
| Four for shares, rewards and fees, where the engine had needed most repairs | 2 | 4 |
| Eight harder kinds, such as a governor, a council, an order book and payments to many people | 2 | 2 |

All 32 were written [from the guide alone](../tests/core/unseen/README.md), before the engine was run on them. After the first run the failures of the first three sets were repaired in general, with small examples and not for these contracts. Four contracts of the first set also needed a few other lines, because the language refused the old ones. For the last set only the guide has changed so far. The six that failed there:

* **Two need more from the user, and then verify.** For one the search finds no creation that succeeds, and the refusal asks for one with `--example`. The other creates a contract that has to stand in a file of its own. The refusal says only that its package is needed, and the guide did not mention the file. Now it does.
* **One needs what the language does not have**: a constructor that creates a contract.
* **One meets a fault of the compiler**: a record with a list of addresses beside a single address is refused ([example](../tests/core/unseen/causes/ListBesideValue.hence)).
* **For two the proof is missing.** In the governor three methods stay open, for two reasons ([one](../tests/core/unseen/causes/ChosenEntry.hence), [two](../tests/core/unseen/causes/LaterEnd.hence)). The payments to eight people get no answer in 25 minutes.

For your own contract the first runs are the better guide: 11 of 32. Their author also works on the engine, so you may meet more gaps than these runs did.

## What to expect

* **Write equations, not algorithms.** `let q = max ? { q * price <= budget }` describes a result. The language has no loops, no iteration limits and no starting guesses.
* **State only limits that belong to the protocol.** Do not add a cap to make a proof easier unless users should see it. If a total really has a limit, declare it.
* **Treat deployments as trials.** The language, the packages and the storage layouts can still change without a way to convert them.
