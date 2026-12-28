# State of the beta

The [second beta](../BETA.2.md) includes a verified 3pool build, improvements to recovery from bytecode and a framework for proving properties directly from a specification. [Gas measurements](gas.md#3pool-regression-check) cover the same pool histories as beta.1. The beta.2 proof uses the example tokens and a 64-bit clock. The development build verifies the same specification with the example tokens and the full EVM clock. [Import coverage](../BETA.2.md#import-coverage) is specific to the tested compilers and programs.

## Earlier results from beta.1

The results below describe the first beta. The [plan](../BETA.md) says what a release needs, and has the [state of each milestone](../BETA.md#milestones). What the beta cannot do is listed under [limits](limits.md).

**Since alpha.3** one engine has taken the place of several, and the language has changed. Packages, options and sources of 0.1.0-alpha.3 are not supported. Its download stays on its [release page](https://github.com/snjax/hence-lang/releases/tag/v0.1.0-alpha.3).

For beta.1 the verifier accepted these contracts and rejected at least 20 modified variants of each contract.

* tables of allowances and a token, for any number of spenders,
* one exchange of 3pool, where the curve is an equation, with the same condition for its tokens as the whole pool below,
* shops that ask other contracts for a price,
* a flash loan during which the contract allows chosen methods and no others,
* a contract with its mathematics in a library,
* a contract that is upgraded to a second version,
* a share ledger with properties that are proved from its source,
* the market of Uniswap V1 with all its methods, for any token that answers, and the factory that creates it. With a token that returns nothing, such as USDT, every payment reverts,
* the mathematics and the interface of Curve's 3pool with all its methods, together with its LP token. It is not equivalent to the deployed contract. It rounds the exact solutions in favour of the pool, where the old code stops an iteration. So amounts can differ in their last digits, and by more in a very uneven pool. It refuses tiny deposits, in our samples up to about 10^-12 dollars, and holds at most 10^12 dollars of each coin ([all differences](../examples/core/README.md#where-the-pool-differs-from-the-2020-contract)).

The [beta.1 notes](../BETA.1.md#where-the-numbers-come-from) list the runs and engine revisions behind the historical results below.

**3pool is proved with the tokens of this repository, not with DAI, USDC and USDT.** Its theorem holds only if all three coins were created with the package of our [Token](../examples/fixed/Token.hence) and the LP token with that of [CurveLP](../examples/core/CurveLP.hence). It says nothing about a pool that holds the real coins. The proof has 943 paths. On a server with 32 threads that other tests used too it took 61 minutes on `533e1899a`, and 46 on `108c356be`. The beta.1 engine also proved all 943 paths. The numbers for the list of reverts and the altered variants are from `533e1899a`.

## How general the engine is

**Hence can refuse a right contract.** For the [independent round](../BETA.1.md#independent-round) AI models that have not worked on the engine wrote three pairs of a vault and a lending market from this guide. All six specifications are right, and Hence refused all six on the first run. After each pair we repaired causes of the refusals in general. `533e1899a` verified the first two pairs, unchanged. **`108c356be` refused both contracts of the last pair again.** After more repairs we have not tried this pair on the release.

[core_corpus.py](../scripts/core_corpus.py) compiles each specification of a list and lets the engine prove its runtime code without any help. The list has all [examples](../examples) outside of `examples/core`, and the specifications in `tests/auto` and `tests/formula`. On `533e1899a`, with at most 400 seconds for each, it proved 113 of 115. [Pool](../examples/pools/Pool.hence) took longest, 204 seconds in this run and up to 308 in others, so with less time the count is 112. The compiler refused the other two, [WideBid](../examples/auto/WideBid.hence) and [ExactOut](../examples/auto/curves/ExactOut.hence), and rightly: they stored a number without any limit in a field of type `UInt`. With the type `uint256` a call with a larger number fails, and both are proved.

Six of the specifications were written [from the guide of the version before this one, without running Hence](../tests/auto). All six are proved. These proofs leave out the constructor and the list of reverts. A milestone needs the full certificate. The expected result of each source is [stored](../tests/core/corpus.json), and the program fails if a proof is lost.

How far this carries to a contract that nobody tried before:

| Contracts written from the guide alone | Verified on the first run | Verified now |
| --- | ---: | ---: |
| Twelve common kinds, such as a vault, a loan, an auction and a multi-signature wallet | 3 | 12 |
| Eight more common kinds, such as a lottery, a timelock and a bonding curve | 4 | 8 |
| Four for shares, rewards and fees, where the engine had needed most repairs | 2 | 4 |
| Eight harder kinds, such as a governor, a council, an order book and payments to many people | 2 | 6 |
| Twelve vaults and markets with 12 or 13 methods each, such as a loan in ether, a swap pool and a vault with a fee | 10 | 12 |
| Eight with one method that calculates a lot, such as a liquidation with interest or a sale at a falling price | 0 | 5 |
| Six pools whose share price must not fall, such as a pool of three tokens and a vault that can lose money | 1 | 1 |

All 58 were written from the guide alone, before the engine was run on them. The author of the six pools also knew which form of a share price a rule planned for a later version covers. That rule was not in the engine when they first ran. A part of it is in this release. The first 32 are [in this repository](../tests/core/unseen/README.md), the last 26 are not. After the first runs the failures were repaired in general, with small examples and not by special rules for these contracts. **Only the first column says something about a new contract.** The numbers in the second one are from after repairs of just the causes that these contracts had shown. For the last three rows they are from the engine of this release, for the others from `533e1899a`. Four contracts of the first set also needed a few other lines, because the language refused the old ones. Two of the eight harder kinds are left. They meet a limit of the beta and are refused at once, with the line and the reason. In one a constructor creates a contract ([example](../tests/core/unseen/causes/CreatedAtOnce.hence)). The other pays up to eight people in one method, which makes more than 1,024 cases ([example](../tests/core/small/TooManyGuests.hence)).

**A pool that promises the value of a share, with several assets or with debts.** This is the main gap of this version. A vault with one asset can promise that no call lowers the value of a share, as our [Vault](../examples/core/Vault.hence) does with `nondecreasing((assets + 1) / (supply + virtual))`. Pools of two or more assets with this promise mostly do not verify. Of the five fresh ones only a swap pool with a fee does. One that keeps its fee apart and one for stable prices had no answer after 15 minutes. One with three assets was refused with one open condition, about a loop for a division. The compiler refuses the one with weights, because it divides by a value of three words. A lending pool with one asset did not verify either. Its price counts the debts with their interest, and all 8 of its open conditions are this promise. We took this promise out of a variant of the pool with weights, which checks a limit before it divides, and changed nothing else. On `533e1899a` it was refused with the promise and verified without it. Without the promise the certificate does not say that a share keeps its value. The build says that the contract is refused, or it gives no answer. That does not mean that the contract is wrong. Small examples with two assets do verify, but each has only a part of a real pool: [Pool](../examples/pools/Pool.hence) has swaps and withdrawals and takes deposits only while it is empty, and [Join](../examples/auto/curves/Join.hence) has nothing but deposits. **3pool and the market of Uniswap V1 verify, but their specifications do not promise this,** so the certificate says nothing about it.

If a method of yours combines several rounded quotients, expect a refusal or a long search, and try this method first. For your own contract the first runs are the better guide: 22 of 58. Their author also works on the engine, so you may meet more gaps than these runs did.

## What to expect

* **Write equations, not algorithms.** `let q = max ? { q * price <= budget }` describes a result. The language has no loops, no iteration limits and no starting guesses.
* **State the limits that belong to your protocol.** A sum needs no others, a quotient often does. [When and how](troubleshooting.md#a-correct-contract-is-refused).
* **Treat deployments as trials.** The language, the packages and the storage layouts can still change without a way to convert them.
