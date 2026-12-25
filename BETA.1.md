# Hence 0.1.0-beta.1, draft notes

**Draft of 25 December 2026. There is no beta release.** The owner decides whether and when this is published. The engine and the compiler of this release are those of commit `533e1899a`. **Its runs have not ended.** Until then the results and numbers on this page are from the candidate before it, `108c356be`, or from the commit that the [table of the runs](#where-the-numbers-come-from) names. There `Pending` stands at each run that was not repeated yet.

This beta is for people who want to try Hence on small contracts of their own. Do not put other people's money into a contract because Hence has verified it, unless somebody has reviewed its specification and read the reports.

You write the protocol as mathematics in a `.hence` file. The compiler looks for an implementation, and Lean checks one theorem about the exact creation code and runtime code. You write no Lean and no loops.

## What is certified

The certificate of a package covers any number of transactions, with code of others before, between and during the calls. It says:

* A call that succeeds returns, stores and logs what the specification says.
* No other storage of the contract changes. If a call changes a slot, this slot belongs to a field that the specification changes. A slot that belongs to no field never changes, with one exception: an upgrade changes the word with the version and the address of its code.
* A call reverts only for a reason in the specification, if it has enough gas. The report lists these reasons for each method. The [trust page](docs/trust.md#what-the-theorem-says) names rare exceptions for libraries and upgrades.
* Every method and the constructor have a gas bound that fits a transaction, 16,777,216 gas by default. The gas that called and created contracts use comes on top. A call after an upgrade needs more. For it the report states an amount that is proved to be enough, but not that the call never uses more.
* An entry that the source does not allow during an external call reverts, views included. Only while your contract makes a static call, its views may still answer, with the state before that call.
* All of this holds as long as no two hashes collide, because two table entries could then share a storage slot. The report states a bound for the probability.

[The trust page](docs/trust.md#what-the-theorem-says) has the exact list with the names in the theorem, and what it does not say.

All eleven [milestones](BETA.md#milestones) of the beta passed on `108c356be`. The runs on this release have not ended.

**The [independent round](#independent-round) has failed.** A new author wrote two contracts from the guide alone, and Hence refused both, although both specifications are right. In three rounds none of the three pairs passed its first run, and none of their six contracts verified. After repairs `108c356be`, the candidate before this release, verified the first two pairs. **We tried the last pair once more on that candidate, and Hence refused both contracts again.** After more repairs we have not tried it on this release. So expect that it can refuse a right contract of yours as well. That is a gap in what it can compile or prove, not a wrong proof.

**3pool is proved with the tokens of this repository, not with DAI, USDC and USDT.** `ThreePool.hence` has the mathematics and the interface of Curve's 3pool. It is not equivalent to the deployed contract. It rounds the exact solutions in favour of the pool, where the old code stops an iteration. So amounts can differ in their last digits, and by more in a very uneven pool. It refuses tiny deposits, in our samples up to about 10^-12 dollars, and holds at most 10^12 dollars of each coin ([all differences](examples/core/README.md#where-the-pool-differs-from-the-2020-contract)).

Its theorem holds only if all three coins were created with the package of our [Token](examples/fixed/Token.hence), and the share token with that of [CurveLP](examples/core/CurveLP.hence). The code of the real coins is not ours. So the theorem says nothing about a pool that holds them, nor about the pool that runs on Ethereum. The same holds for Exchange, one trade of this pool. The market of Uniswap V1 has no such condition: its token may have any code. That does not mean that every token is usable: with [USDT](#limits) every payment reverts, in the market as well as in 3pool and Exchange. A [table](examples/core/README.md#other-contracts-that-they-call) says for each example which contracts it can call.

You can also call another contract without `certified`, as the market of Uniswap V1 and [OpenShop](examples/core/external/OpenShop.hence) do. The theorem then has no condition on that contract. It says which calls your contract makes and what it does with each answer, whatever the other one does. Exchange verifies in this form too, also with `bool?`. For 3pool this is planned after the beta, without a date.

These contracts pass together with all their faulty variants, at least 20 for each. A faulty variant is a copy whose bytecode or source was changed so that it is wrong, and every one has to be rejected:

| Contract | What it shows |
| --- | --- |
| [Limits](examples/auto/Limits.hence), [Token](examples/fixed/Token.hence) | Allowances for any number of spenders |
| [PriceFeed](examples/core/external/PriceFeed.hence) and three shops | A called contract that is known [by its interface](examples/core/external/OpenShop.hence), [by an assumption](examples/core/external/TrustingShop.hence) or [by its certificate](examples/core/external/BoundShop.hence) |
| [Pot](examples/core/Pot.hence) | Shared mathematics in the contract or in a library, with the same theorem |
| [Exchange](examples/core/Exchange.hence) | One exchange of 3pool with two of our own tokens. The curve is an equation in the source |
| [Savings](examples/core/upgrade/Savings.hence) and [SavingsV2](examples/core/upgrade/SavingsV2.hence) | An upgrade that converts the storage, from the creation of the first version on |
| [Lender](examples/core/Lender.hence) and [NestedOffer](tests/core/small/NestedOffer.hence) | Chosen methods may run during an external call, and only those |
| [ShareLedger](examples/auto/ShareLedger.hence) | [Properties](examples/core/properties/ShareLedger.hence) that are proved from the source and hold for the bytecode |
| The [market](examples/core/uniswap/Exchange.hence) of Uniswap V1 and its [factory](examples/core/uniswap/Factory.hence) | A whole protocol. One theorem covers the factory and every market that it creates, with [any token that answers](#limits) |
| [ThreePool](examples/core/ThreePool.hence) and its share token [CurveLP](examples/core/CurveLP.hence) | The mathematics and the interface of Curve's 3pool, with all methods. The coins are our own Token, see above |

A package also holds hints, which tell `verify` where the code has loops, joined paths and shared functions. On commit `108c356be` we attacked a small contract with 50 altered packages. In all of them such hints were false, and in 48 the code was wrong as well. `verify` refused all 50. We did not attack such hints together with external calls, libraries or upgrades, nor in large contracts.

How far this carries beyond them: the engine proved the runtime code of 113 of 115 smaller [specifications](examples) without any help, Limits, Token and ShareLedger among them. The count depends on the machine: [Pool](examples/pools/Pool.hence) needs most of the 300 seconds that each one gets, and on a busy machine it runs out of them. Then it is 112. Six were written [from the guide of the version before this one, without running Hence](tests/auto), and all six are proved. The [state of the beta](docs/beta.md#how-general-the-engine-is) names the two that are left with the reason.

How far this carries to a contract that nobody tried before:

| Contracts written from the guide alone | Verified on the first run | Verified now |
| --- | ---: | ---: |
| Twelve common kinds, such as a vault, a loan, an auction and a multi-signature wallet | 3 | 12 |
| Eight more common kinds, such as a lottery, a timelock and a bonding curve | 4 | 8 |
| Four for shares, rewards and fees, where the engine had needed most repairs | 2 | 4 |
| Eight harder kinds, such as a governor, a council, an order book and payments to many people | 2 | 6 |
| Twelve vaults and markets with 12 or 13 methods each, such as a loan in ether, a swap pool and a vault with a fee | 10 | 11 |
| Eight with one method that calculates a lot, such as a liquidation with interest or a sale at a falling price | 0 | 1 so far. Pending |
| Six pools whose share price must not fall, such as a pool of three tokens and a vault that can lose money | 1, on this very release | 1, nothing was repaired for them |

All 58 were written from the guide alone, before the engine was run on them. The author of the six pools also knew which form of a share price a rule planned for a later version covers. That rule is not in this release. The first 32 are [in this repository](tests/core/unseen/README.md), the last 26 are not. In the set of four, two mistakes of the author were corrected before the first run. After the first runs the failures were repaired in general, with small examples and not by special rules for these contracts. **Only the first column says something about a new contract.** The numbers in the second one are from after repairs of just the causes that these contracts had shown, except for the six pools. Four contracts of the first set also needed a few other lines, because the language refused the old ones. Two of the eight harder kinds are left. They meet a limit of the beta and are refused at once, with the line and the reason. In one a constructor creates a contract ([example](tests/core/unseen/causes/CreatedAtOnce.hence)). The other pays up to eight people in one method, which makes more than 1,024 cases ([example](tests/core/small/TooManyGuests.hence)).

**The last three sets show where the engine still fails most.** Of the twelve vaults and markets the swap pool is refused. In five of its methods the engine does not find that the price of a share cannot fall. Of the eight with much calculation none verified on the first run: three were refused, and five had no answer after 15 minutes. Of the six pools one verified, two were refused and three had no answer: two of them ran out of their 15 minutes, and our own limit stopped the third at 20 GB of [memory](#limits), in the last step. In one of the two refused pools, three of the four open conditions are about the price of a share, the [main gap](#limits) of this version. So if a method of yours combines several rounded quotients, expect a refusal or a long search, and try this method first.

<a id="independent-round"></a>

### The independent round: failed

For the [independent round](docs/pair-round.md) an author who has not worked on the engine writes a share vault and a lending market from the guide alone, and the results that every call should have. The files are sealed before anybody who works on the engine reads them. They run once, unchanged.

**The last pair failed on 25 December 2026, and it has not been verified since.** Both specifications are right. The pair failed on `6e295e9ee`. It was tried again after repairs. Their authors had not seen the files, but worked from descriptions of the refusals and from small contracts that the reviewer wrote after the run. The second try was on `108c356be`, the candidate before this release, once and unchanged, and Hence refused both contracts again. It named no counterexample. We then compiled both without a proof and replayed the 505 calls of the author: all gave the expected results. That is a test and no proof, and Hence does not hand out such a package. After that we repaired the engine again, in the same way. **We have not tried the pair on this release,** so we don't know whether it verifies now. No new author has tried this release yet.

**The two sealed pairs before it failed** on earlier states of the engine. Hence refused all four contracts, although their specifications are right. We repaired the causes in general, with small examples of our own. Now both pairs verify unchanged, and all 873 calls give the expected results.

**So none of the three sealed pairs passed its first run, and none of their six contracts verified in it.** Four of the six verify now. In a trial before them, which was not reviewed, the vault verified on the first run and the market was refused. All authors were AI models, and so was the reviewer, who has worked on this release. [The page on the round](docs/pair-round.md#the-rounds-so-far) tells what happened with each pair, and what was not as the procedure wants it.

For your own contract the first runs are the better guide, here and in the table above, where 22 of 58 verified. The author of those 58 also works on the engine, so you may meet more gaps than they did.

## What you have to trust

| Part | Why |
| --- | --- |
| Your specification | A wrong formula gives a correct proof of the wrong thing |
| Lean 4.35.0, with its native evaluation and the C compiler that ships with it | Large finite checks run as compiled code. The report lists them under `native` |
| Z3 5.5.0, cvc5 1.5.0, our translation of conditions for them, and the program that puts their answers together | Lean believes either one when it says that a condition has no counterexample, without checking it. The report lists these conditions under `solvers` |
| The model of the EVM | It describes Cancun. Ethereum has had two upgrades since then, Pectra in May 2025 and Fusaka in December 2025. We have not compared the model with their rules. It does not describe errors in a client either |
| Each contract that yours calls as `certified` was created with the creation code of its package | The certificate cannot see this. The report lists it under `deployment`. Equal runtime code is not enough |
| Keccak-256 behaves like a random function | The bound for collisions is a theorem about random functions |

The compiler and its hints are not on this list. A mistake there can make a build fail, but it cannot make a false certificate. The engine runs as machine code, made by the C compiler that ships with Lean. `--tactics interpreted` checks a package without that compiler and takes longer.

There was no independent audit.

## Limits

* **A pool of several assets that promises the value of a share.** This is the main gap of this version. A vault with one asset can promise that no call lowers the value of a share, as our [Vault](examples/core/Vault.hence) does with `nondecreasing((assets + 1) / (supply + 1))`. Pools of two or more assets with this promise mostly do not verify. None of the five fresh ones did on this release: a swap pool with a fee, one that keeps its fee apart, one with weights, one with three assets and one for stable prices. For the swap pool six of the seven open conditions are this promise, and for the one with three assets three of four. The build says that the contract is refused, or it gives no answer. That does not mean that the contract is wrong. Small examples with two assets do verify, but each has only a part of a real pool: [Pool](examples/pools/Pool.hence) has swaps and withdrawals and takes deposits only while it is empty, and [Join](examples/auto/curves/Join.hence) has nothing but deposits. **3pool and the market of Uniswap V1 verify, but their specifications do not promise this,** so the certificate says nothing about it.
* **Correct contracts that are refused.** This version has no proof for some usual forms, such as a divisor that is a product of two unknown numbers. [Troubleshooting](docs/troubleshooting.md#a-correct-contract-is-refused) names some of them, each with a form that verifies.
* **USDT, and other tokens that return nothing.** They cannot be used in our examples 3pool, Exchange, Vault and the market of Uniswap V1. Their interface demands an answer from `transfer` and `transferFrom`, so every payment reverts, already that of the first deposit. In your own contract write `bool?` for the answer in the `abi` section, as on the [language page](docs/core-language.md). These examples do not have it yet.
* **Tokens that keep a part of each transfer.** 3pool and Exchange book the full amount, so the books of the pool exceed its balance. In 3pool the last holder then cannot withdraw everything.
* **Promises about the ether of a contract.** An `invariant` or a `property` cannot mention `self.balance`. So a contract that holds ether for others, such as a wrapped token, an escrow, an auction or a splitter, cannot promise that its ether covers what it owes. You can still state the total that it owes, such as `invariant sum(Holder.balance) = supply`, and the certificate proves that every call changes this total and sends ether as the source says. Check the last step yourself: every payment out has to lower the total by at least the same amount, and nothing but a payment in may raise it.
* **What the language cannot say.** There is no hash function and no check of signatures, so a contract has to ask another one for them. A `permit` for a token cannot be written. A view returns values or single fields, not a whole record by its name. A list has a fixed length, such as `address[3]`. So callers cannot choose the length of a batch: it has a fixed number of lines, and unused ones are zero ([example](tests/core/unseen/third/BatchPayments.hence)). A token with many ids verifies, also if it sends a fixed number of them in one call ([example](tests/core/small/Items.hence)). But `safeBatchTransferFrom(address,address,uint256[],uint256[],bytes)` of ERC-1155 cannot be written, since its lists and its data have any length. No method takes or passes on data of any length, such as the `bytes` of a multisignature wallet. If a call to another contract reverts, the reason that it gave is lost, and your contract [reverts without data](docs/core-language.md#the-data-of-a-revert).
* **What a claim cannot say.** An `invariant` or a `property` speaks only about the fields of the contract. It cannot mention the balance of a token, the answer of a price source or the result of one call. `nondecreasing(...) except (settle)` leaves out every call of `settle`, not only some of them.
* **Large protocols take long.** The proof of 3pool as a whole has 943 paths and took 46 minutes, with 12 paths at a time on a machine with 32 threads that other programs used too. On an earlier commit, with the same paths, it took 35 minutes and up to 11.5 GB of memory. It is one process, so more machines do not help.
* **Memory for the last step.** When all parts are proved, the build says "Lean checks the finished proofs once more". This step can need far more memory than the search before it. A lending contract of 188 lines, which is not in this repository, had all 134 parts proved after about six minutes and then used more than 20 GB. Our own limit stopped it there, so we don't know how much it needs. **Pending:** the cause, and a run with 40 GB. The size of a contract does not tell: 3pool is much larger and took 8 to 12 GB. If the system stops Lean because the memory is full, `hence build` ends with "the certificate failed for no stated reason", exit code 1 and no package. **Such a build has decided nothing.** The contract is neither verified nor refused.
* **A single path can take half an hour.** In the lending market of the [second pair](docs/pair-round.md#the-second-pair) one path of the liquidation took 25 minutes on a busy machine. In the meantime `hence build` says once a minute which path it is busy with. That is no sign of a mistake in the contract.
* **Rules about objects with a number as their key can take long.** An example is `invariant each o: Offer, o.lent <= working`, where offers are counted by number. Single paths can then take up to ten times as long as they need to. In one of our examples three paths of a method took about two minutes each. The whole contract verified in nine to fifteen minutes. The cause is known, and the repair is planned for the next version.
* **Extra reasons to revert.** The report leaves out a reason to revert only if a proof shows that it is impossible. So a reason in the list may be impossible, too. For a `require` that a call can fail, being listed is what you expect. Reasons about the curve of a pool can stay although they may be impossible. In 3pool we believe this of eight. They concern the fee and the payment when somebody withdraws in one coin. One kind of reason needs a stored time that is later than the block. If the engine proves that no call gives this field a value later than its own block time, the report does not print the reason and only counts it: "Not shown: 1 reason that needs a block time before that of an earlier call". Such a reason can only occur if block times run backwards, for example on a test chain whose clock you set back. The engine has no such proof for the state after a call with `during` and for a version with `upgrade from`. With `--json` every reason without a proof has `"undecided": true`, and those that are only counted also have `"backwards": true`. The list never leaves out a reason that can occur while block times do not decrease.
* **Which reason a report names.** The size of the arguments and of the ether of a call is checked before the debits of the method. So the report can list that an amount does not fit such a call, although the debit would refuse the same transaction. A result of a method comes after the debits. A reason inside a `return` is shown with the line of the statement before it, or of the method head if there is none. The proof is not affected.
* **Explanation of a failure.** If a proof fails, the engine searches for example values that show why. The search ends after a few seconds, so on a busy machine the same failure can come with another example or with none. A certificate never depends on this.
* **Counters during a call.** A counter of new entries cannot overflow, because there are only 2^160 addresses to enter. The engine uses this argument only for methods that run while no call of the contract is open. If you allow such a method with `during`, the contract does not verify yet ([example](tests/core/small/GuestClaims.hence)).
* **A property that names one account.** `hence prove` can leave a true property about one account open if a method changes the number that the account is compared with, and the property then follows only from a rule about every account. An example is `Account(agent).debt <= cap` with `invariant each a: Account, a.debt <= limit`, `invariant limit <= cap` and a method that lowers `cap`. It then says "No example was found". Claim the rule for every account instead, `each a: Account, a.debt <= cap`, or write it as an invariant of the contract. Both are proved.
* **A fee as the least number, on a part of the assets.** Take `gross = shares * assets / supply` and then `fee = min ? { fee * 10000 >= gross * 50 }`. If nothing in the method bounds `gross`, neither a check nor a later subtraction such as `supply -= shares`, the build can end without an answer. Put `require shares <= supply` in front of it. With this line our example verified in seconds.
* **One open condition for each path.** If a proof fails, the report names one open condition for each path of the code. There can be more behind it. So a contract can fail again, for another reason, after you have dealt with the first.
* **Libraries.** `--library ADDRESS` moves shared mathematics to a second contract, which has to stand at this address. The report says what you have to check about its account. A version that replaces another one cannot have a library.
* **Created contracts.** A constructor cannot create another contract ([example](tests/core/unseen/causes/CreatedAtOnce.hence)). A method that works only once can. A contract that another one creates cannot read the block time or call others in its constructor ([example](tests/core/small/MakerOfClocked.hence)).
* **Many cases in one method.** The engine proves each way through the branches of a method on its own, and each way in which entries that it changes can be the same. More than 1,024 cases are refused at once ([example](tests/core/small/TooManyGuests.hence)).
  * Each payment or branch that a call can leave out doubles the cases, and at least about doubles the time for the proof.
  * **Branches that compare different arguments take long,** such as `if k0 > 5 { require a <= b } else { require a <= c }`, since each of their ways is a proof of its own. Ten such branches in a row, the most that the limit allows, verified in 14 to 23 minutes on four threads, on machines that other programs used too. If a root is searched after them with a loop, eight verified in 18 to 26 minutes, and ten in 65 to 72 minutes with almost 13 GB of memory. Runs on older commits took between 16 minutes and an hour and a half for the same contracts. Eleven are refused within seconds, with "there are 2048 ways through the branches in lines" and the lines. A method can also stay below 1,024 cases and still have more than 8,192 paths in the code, for example with ten branches and two roots. It is refused as well, with "there are more than 8192 paths through it". Ten branches that all compare the same number verified.
  * Paying into the accounts of eight people makes 4,140 cases, since any of them may be one person. In a contract that credits several accounts in one call and logs each amount that is not zero, four people verify in three to five minutes and five are refused. Without the condition around the log, five verify as well. Such a contract also logs amounts of zero. Eight payments in one call verify if none of them stands under a condition.
  * Handle fewer people in one call, or let each of them claim.
* **Some formulas with very large intermediate results.** If the arguments are not limited, the build refuses these or gives no answer:
  * Three factors divided by two, such as `a * p * u / (q * v)` ([example](tests/core/formulas/ThreeByTwo.hence)). It verifies if the second divisor is a constant, as in `a * p * u / (q * 10^6)`, but that can take more than a minute.
  * A subtraction from a quotient that can exceed 2^256, if the result is multiplied again, such as `(a * b / s - m) * k` ([example](tests/core/formulas/QuotientLess.hence)). A reward per token with a running sum has this shape. With [three limits](docs/core-language.md#values) it verifies in under a minute. Without them [our example](tests/core/formulas/RewardPerToken.hence) verified too, but took about nine minutes on a busy machine.
  * A quotient less a number, times the same divisor, such as `(a / s - m) * s / 10^18` ([example](tests/core/formulas/QuotientTimesDivisor.hence)). A fee on the gain above the best value so far has this shape.
  * A product of two products, such as `(a * b) * (a * c)` ([example](tests/core/formulas/ProductOfProducts.hence)). Leave out the parentheses: `a * b * c * d / 10^18` verifies.
  * The third power of a product behind a division, such as `x * x * x / 10^18` with `x = a * b` ([example](tests/core/formulas/CompoundSeries.hence)).

  The [folder of these examples](tests/core/formulas) has 56 small contracts for the usual formulas of DeFi, such as fees, shares, interest, vesting and auctions. 48 of them are marked `VERIFIED`. The other eight are marked `OPEN`. One of these, the reward per token, verifies if it gets more time than our tests give it.
* **Time for a proof.** The limit for a path counts the work of Lean but hardly that of the solvers, and one question to a solver may take up to a minute of processor time. So a path with many hard questions can run far longer than its limit suggests. The build names it once a minute.
* **Equations in both directions.** If a method knows the same equation between state variables in both directions, for example from `invariant x + y == z` and `require z == x + y`, Hence rejects the contract although it is correct. The open condition says "the search ran out of its budget" with "maximum recursion depth has been reached". Write the second equation in the same direction as the first, here `require x + y == z`, and the contract verifies.
* **Choices that name each other.** If a method requires two equations that name each other's value in the last branch of a choice, for example `a == (if c > 5 then b else p)` and `p == (if c > 9 then q else a)`, and then searches for a root or another greatest or least number, Hence can end without an answer. It reports "the certificate failed for no stated reason", or it goes on searching until you stop it. The contract is then not verified, but nothing wrong is accepted. Turn both choices round, each with the opposite condition: `a == (if c <= 5 then p else b)` and `p == (if c <= 9 then a else q)` mean the same and verify.
* **A search over a choice with `&&`.** A contract may be rejected with an open condition if a greatest number (`max ?`) is taken over a value of the form `if ... then ... else ...` whose condition contains `&&`, and this number is then tested for zero or used as a divisor. The rejection does not mean that the contract is wrong. Nested conditions, `if a then (if b then x else y) else y`, avoid it.
* **A long chain of fees with a minimum before a root.** If a method takes three or more such fees one after the other, each from what the last one has left, and then searches for a root with a loop, Hence can refuse it with "the code does not find the number". One step is `let fee = if v / 100 > 1 then v / 100 else 1` and `let left = if v > fee then v - fee else 0`. Write the second line as `let left = v - (if v > fee then fee else v)`, which means the same. Chains of more than five may get no answer in several minutes.
* **A search that changes one entry of a table.** A searched number is refused if its condition picks an entry by an argument and the code computes the number with a division. An example is the payment of a pool, `min ? { volume(with(x, i, y)) >= kept }`, where `with` puts `if k == i then y else x[k]` for each `k`. The message is "the code does not find the number". Give the product of the other entries a name first: `let others = if i == dai then x[usdc] else x[dai]`, and then `min ? { y * others >= kept }`. The difference of two such payments, with and without a fee, is still refused for a pool of three tokens. We know no way round for that yet.
* **Roots after an open call.** After a call that leaves methods open with `during`, a method cannot search for a root with a loop or ask a library ([example](tests/core/small/RootAfter.hence)). Compute such a value and store it before the call. If you store it only after the call and an invariant limits the field, state this limit with a `require` before the call as well, in the example `require r <= 2^50`.
* **Constructors that search.** A constructor cannot search for a root yet, except for that of a constant. So one that needs the root of its argument is refused ([example](tests/core/small/RootOfArgument.hence)). Take the root as an argument as well and require that it is the right one: `require r^2 <= a && a < (r + 1)^2`. Methods can search.
* **Strings** have a greatest length. They work in arguments, results and storage. They are refused in calls to other contracts, in `create`, in events and errors, and in contracts that are upgraded ([example](tests/core/small/SignV2.hence)). After `require a == b` for two string arguments, Hence can refuse a method that stores the first of them. Store the second one, `name = b`, which is the same string. It can also refuse a method that returns a choice by such a comparison, for example `if a == b then 1 else 0`.
* **Upgrades** cover two versions. A version that calls others or needs a loop cannot be replaced or replace another one. The [language page](docs/core-language.md#upgrades) has the full list, and one step that you have to check yourself when you deploy the new version.
* **Block times.** A contract that stores `now` plus a delay, or multiplies a time, can need `--clock N`. Its certificate then holds for block times below 2^N seconds. If a search runs out of its budget in a method that computes with the block time, the report says that `--clock 64` can make the proof much shorter. For a stored time a field of type `uint256` is enough.
* **Successful calls.** The report shows a successful call of each method, or `null` if the search found none. `null` does not mean that there is none. The search tries random calls, always from the same starting value, so a missing call can be mere bad luck. In this release that is so for `settle()` of [SealedBids](tests/core/unseen/third/SealedBids.hence): with other starting values the search finds a call. If the search finds no creation that succeeds, the build is refused until you name one with `--example`.
* **Older versions.** Packages, options and sources of 0.1.0-alpha.3 are not supported.
* **Creations.** The certificate covers creations with exactly the creation code of the package, whatever bytes follow it. It says nothing about a contract with the same runtime code that was created in another way.

## Gas

Hence does not win everywhere, and with large contracts it loses clearly. The calls of 3pool cost 39 % more gas than the best reference and its deployment 153 % more. For the market of Uniswap V1 it is 7 % and 78 %. The largest loss in a single call is 52,629 gas, for adding one coin to 3pool, which is 58.5 % more. In percent the largest is 149.7 %, for `ramp_A` of 3pool, and five of its six exchanges cost about 60 % more. Hence is cheaper in 5 of 30 calls of 3pool and in 2 of 27 of the market.

The table compares it with the cheapest builds of three other compilers, solc, Solar and Lithe. The lowest number of each row is in bold.

<!-- gas-table -->

| History | Hence | solc | Solar | Lithe | Hence minus best |
| --- | ---: | ---: | ---: | ---: | ---: |
| Token, deployment | 197,685 | 250,536 | **192,005** | 197,144 | +5,680 (+3.0 %) |
| Token, 47 calls | 1,449,044 | 1,424,089 | **1,415,066** | 1,417,661 | +33,978 (+2.4 %) |
| Token, 47 calls, none of zero | **1,472,404** | 1,481,746 | 1,472,584 | 1,475,840 | −180 (−0.01 %) |
| Allocation, deployment | 93,862 | 102,228 | **93,442** | 96,581 | +420 (+0.4 %) |
| Allocation, 18 calls | **451,434** | 452,331 | 451,526 | 451,562 | −92 (−0.02 %) |
| Uniswap V1 market, deployment | 1,335,469 | 1,180,329 | **752,034** | 1,055,681 | +583,435 (+77.6 %) |
| Uniswap V1 market, 27 calls | 1,703,035 | 1,607,766 | **1,587,382** | 1,606,149 | +115,653 (+7.3 %) |
| Uniswap V1 factory, deployment | 1,380,959 | – | – | – | – |
| Uniswap V1 factory, 6 calls | 2,752,610 | – | – | – | – |
| 3pool, deployment | 3,807,030 | 2,147,655 | **1,501,966** | 1,965,610 | +2,305,064 (+153.5 %) |
| 3pool, 30 calls | 2,509,862 | 1,841,142 | **1,801,777** | 1,812,925 | +708,085 (+39.3 %) |

| Single calls | Hence is cheaper | Hence costs more | Largest gain in gas | Largest loss in gas |
| --- | ---: | ---: | ---: | ---: |
| Uniswap V1 market | 2 of 27 | 25 of 27 | −273 (−0.5 %) in `transfer approved shares` | +10,787 (+13.2 %) in `tokenToTokenSwapOutput` |
| 3pool | 5 of 30 | 25 of 30 | −8,497 (−9.9 %) in `withdraw_admin_fees` | +52,629 (+58.5 %) in `add one coin` |

The factory has no reference. Its `createExchange` cost 1,337,545 gas, with the creation of the market. The frame of the factory used 124,070 of it, and its bound is 124,070.

Measured at `108c356be`. Every package was verified first, and no frame used more gas than its proved bound.

<!-- /gas-table -->

[The guide](docs/gas.md) says how this is measured. The differences have these reasons:

* **Token.** Most of the loss in the first history comes from transfers of zero: the reference skips the storage for them, and Hence does not.
* **Allocation** has no slot for `fees`, since [an invariant determines it](docs/core-language.md#state).
* **The market** reads the address of its token from the storage, and the references have it in the code. It contains its calls to other contracts once and not at every place. That makes its deployment cheaper than it would be with a copy at every place, and each call a little dearer.
* **3pool** loses most. Hence gives every field a slot of its own, and the references keep several small values in one. This is most of the additional gas of an exchange. The rest is arithmetic, since each round of a search for a root needs more instructions. The deployment is dear because some large formulas stand in the code several times. To keep several small values in one slot is the first gas work planned after the beta.
* **The references of the market and of 3pool accept less** than the specification: the market refuses amounts from 2^122 on, and 3pool the times from 2^56 on. An equal contract would cost more. We did not measure how much.

The shares of storage and arithmetic come from an earlier measurement, before the proofs of these two were complete.

## Try it

Install the archive as in the [guide](npm/README.md). Then, in an empty folder:

```sh
hence examples
hence explain examples/core/Lender.hence
hence build examples/core/Lender.hence Lender
hence verify examples/core/Lender.hence Lender
hence prove examples/core/properties/ShareLedger.hence
```

The first command compiles the engine, and the first `build` also its tactics. Together this takes several minutes, once for each version. `verify` is what the recipient of a package runs. The report names what you still have to check yourself.

To repeat the full check, run in a checkout `python3 -B untrusted/beta_ci.py jobs --candidate` for the list of suites, and then `python3 -B untrusted/beta_ci.py SUITE` for each of them. The [beta plan](BETA.md#release-gates) says what each one covers. The proof of 3pool as a whole is one process. On four processors of our own machine, as many as one of GitHub has, the job `core-three-pool-1` with this proof took 65 minutes and 8.2 GB of memory, measured on `108c356be`. `core-three-pool-packages`, which contains the proof too, took 74 minutes there. We have not run them on GitHub itself.

## Where the numbers come from

**For the draft only, to be removed before publication.** The commits below are those of the runs. The release adds only texts to `533e1899a`.

Four expectations of tests were corrected after the runs on `6e295e9ee`: a stored result (CapNamed), a source without a possible call (FeeOnQuotient), and the two named below. All four are part of this release. Tests are not in the archive.

**The group `core-chain` failed on `108c356be`, the candidate before this release.** It played 4,431 calls of 523 contracts and groups of contracts on Anvil. All kept the promised gas. For 68 of them the steps were counted one by one, because this version of Anvil also charges the higher price of calldata since Prague. The comparison noticed 6,612 altered images. Another 2,605 changes alter no example, and 30 could not be judged. The group ended with an error all the same, because two contracts had no example of a successful call where the test expects one:

* **[RipeClub](tests/core/small/RipeClub.hence):** a mistake of this test contract. Nobody could join it, so none of its calls could succeed. Now its creator is a member from the start.
* **[SealedBids](tests/core/unseen/third/SealedBids.hence):** a step back against 6e295e9ee. The search of `build` tries random calls from a fixed starting value and no longer comes across a successful `settle()`. Of twelve starting values five fail on 108c356be, and one failed on 6e295e9ee. The contract verifies, its bytecode is the same, and no proof rests on this search. The test now accepts that this one call is missing.

**With these two changes the test passed** on the same engine and compiler: 4,434 calls with the promised gas, 386 refused calls, and 6,626 altered images noticed. **Pending:** the same run on this release, which has both changes.

Some rows name the archive of a run by the beginning of its SHA-256 digest. For this release it is 3e47c46c3362c276, and for the candidate `108c356be` it was 826c5c9604bfff55. Another version of Node compresses the same files differently, so an archive that you pack yourself from this commit can have another digest. The engine inside is the same: `npm/engine.sha256` in the archive says 456d8d517533a743787f6c86ca48d3eb37988ddb2e35b445cecee4a005b22adf.

Most rows are runs on the release commit. A row names an older commit if it is about the past: a first or failed run, the state after a repair, or an earlier time for comparison. Any other row with an older commit says why it was not repeated.

| Number | Run | Commit |
| --- | --- | --- |
| Faulty variants, all rejected: Limits 34, Token 35, ShareLedger 35, Pot 39, and Allocation 19 in the milestone `gas` | `untrusted/core_suite.py --milestone ID` for each milestone as a whole | **Pending.** So far: 108c356be |
| The same for PriceFeed 20, the shops 29, 31 and 32, and Savings 38 and 57 | The same command | **Pending.** So far: 108c356be |
| The same for Lender 52 and NestedOffer 42 | `untrusted/core_suite.py --milestone reentrancy` as a whole, 94 together | **Pending.** So far: 108c356be |
| 113 of 115 smaller specifications, with at most 300 s for each. The longest, Pool, took 276 s. On a server with a load of about 60 it ran out of its time on 533e1899a, so that run has 112. Built alone it verified there in 268 s | `scripts/core_corpus.py --jobs 2 --seconds 300`, and `scripts/core.py build` for Pool alone | **Pending:** a second run on 533e1899a on a quieter machine. The 113 are from 108c356be |
| All twelve unseen contracts, three on the first run | The [table](tests/core/unseen/README.md) of the unseen contracts | 500f8bdd and eb6cb421, Loan without an option at e76b47e2 |
| The second set: four of eight on the first run, all eight after two repairs of the reader | The [second set](tests/core/unseen/README.md#second-set) on the same page | b1368184 and 4c671381 |
| Four more: two of four on the first run, all four after repairs | The same page | 88ba5a00 and 5e17d070 |
| The third set: two of eight on the first run, six after repairs | The [third set](tests/core/unseen/README.md#third-set) on the same page | af5b0583 and adf62cac |
| Twelve vaults and markets: ten of twelve on the first run, eleven after repairs. The swap pool is refused | `scripts/core.py build` with four threads for each contract, which are not in this repository. Limit 15 minutes | First run: 108c356be. After repairs: 533e1899a |
| Eight contracts with one method that calculates a lot: none on the first run, three refused and five without an answer after 15 minutes. After repairs one verified, two are refused, and three have no answer after 15 minutes. **Pending:** the last two | The same | First run: 6edf1511f, between the two candidates. After repairs: 533e1899a |
| Six pools whose share price must not fall: one verified on the first run, two refused, two without an answer after 15 minutes, and one stopped at 20 GB of memory after all 134 parts were proved | The same | 533e1899a. This is the first run and on the release itself, which the two rows above cannot say |
| All 32 unseen contracts again, each with its recorded result. One report shows less than on 6e295e9ee: that of SealedBids has no successful call of `settle()` any more, see above | `untrusted/core_unseen.py` in eleven parts, 150 sources: these contracts, four with a few other lines, and small ones for the causes of the failures | **Pending.** So far: 108c356be |
| Rules of the examples, tried as properties: 946 in 684 sources, 775 of them proved. None is worse than recorded | `tests/core/spec/test_claims.py` in eight parts | **Pending.** So far: 108c356be |
| Faulty variants of the exchange of 3pool, 41 rejected | `untrusted/core_suite.py --milestone slice` as a whole | **Pending.** So far: 108c356be |
| Faulty variants of the Uniswap market, 177, and of its factory, 42, all rejected | `untrusted/core_suite.py --milestone uniswap-v1` in six parts, 221 of 221 checks, packages a8c63c69cbf2b732 | **Pending.** So far: 108c356be |
| 307 small sources, 306 of them with the result in their first line. RipeClub verified as well, but the report had no successful call to show. With the change described above it passed on its own | `untrusted/core_small.py` | **Pending.** So far: 108c356be |
| The compiler makes the same creation code and runtime code as the candidate before, 108c356be, for all 683 sources that did not change their code. 28 of them it refuses, with the same messages. The one that changed is [RipeClub](tests/core/small/RipeClub.hence), which got a starting state of its own | Every `.hence` file of both commits compiled without a proof, and the hashes compared | 533e1899a |
| Creation and runtime code of 600 sources are the same as on 6e295e9ee. 24 of them compile on neither | Our own comparison, without proofs | **Pending.** So far: 108c356be |
| 218 more contracts that we wrote while we worked on the engine: 215 verified. Three are right and are refused all the same, for [a reason that we know](docs/troubleshooting.md#a-correct-contract-is-refused) | `scripts/core.py build` on contracts that are not in this repository | **Pending.** So far: 108c356be |
| The 56 usual formulas: all 48 marked `VERIFIED` verify, the slowest in 64 s. Of the eight marked `OPEN` the reward per token verifies in 544 s, six are refused after 10 to 725 s, and one has no answer in 900 s. The reward per token with three limits: 15 s | `untrusted/core_small.py --folder tests/core/formulas` with 300 s for each source, and with `--open` and 900 s for the eight. The one with three limits: `scripts/core.py build` | **Pending.** So far: 108c356be |
| 50 altered packages with false hints, all refused. Five harmless ones verify | Our own tests, which are not part of this release | **Pending.** So far: 108c356be |
| 187 packages of a compiler that cheats, all refused. Twelve harmless ones verify | `scripts/test_core_malicious.py` for all of its contracts | **Pending.** So far: 108c356be |
| 120 packages of five contracts, each with one changed instruction: 119 refused. The last one verifies and behaves like the original in every call that was tried | `untrusted/core_mutants.py`, 24 for each contract | **Pending.** So far: 108c356be |
| A market with offers counted by number: verified in 563 s, on earlier commits in 592, 689 and 916 s. Three paths of one method took 144, 147 and 125 s, with a repair that is not in this release 14, 14 and 20 s | `scripts/core.py build` on a contract that is not in this repository | **Pending.** So far: 108c356be. Earlier: e0bb3788d, 8a25ac639 and 1a5fa413e. The three paths: 108c356be and 1a215edd6 |
| 3pool as a whole: 37 methods, 943 paths, 226 of 226 checks with 224 rejected variants. The complete proof took 46 minutes, 12 paths at a time. Earlier: 35 minutes and 11.5 GB of memory | `untrusted/core_suite.py --milestone three-pool` in eight parts, packages c1540c055d27a344 | **Pending.** So far: 108c356be. Earlier: e6b08aa1d |
| Limits from above, measured: four and five fees with a minimum in a row before a root verify in 35 and 198 s, six have no answer after 14 minutes. Four people credited in one call: 215 s, and 261 s on 2f3c37691. Five are refused after 8 s, and verify in 164 s without the condition. Eight payments in one call: 18 s. The fee as the least number verifies in 14 s with the line `require shares <= supply`, and has no answer after 13 minutes without it | `scripts/core.py build` on small contracts, one run each on a shared machine | **Pending.** So far: 108c356be |
| Exchange without `certified`, and also with `bool?` for tokens that return nothing: verified in 333 and 720 s | `scripts/core.py build` on two changed copies of the source, one line and four lines. Their faulty variants were not run | **Pending.** So far: 108c356be |
| **The last pair of the independent round, failed on its first run:** 28 and 22 histories with 505 calls. Both builds refused, after 4,754 s with the compilation of the engine and after 2 s. So no call was replayed | `untrusted/core_round.py run` on the unchanged submission 6e91632e0225d870, with the archive 8c4a8a81b53aaae3 | 6e295e9ee |
| **The last pair again, unchanged, on the repaired engine: both refused,** after 2,401 s with the compilation of the engine. So no call was replayed | `untrusted/core_round.py run` on the submission 6e91632e0225d870, with the archive 826c5c9604bfff55 | 108c356be |
| The last pair without a proof: all 505 calls, 7 refused deployments and 8,535 checks of views and balances agree | The replay of `untrusted/core_round.py` on bytecode from the build of the archive 826c5c9604bfff55, stopped before the proof | 108c356be |
| **The third pair of the independent round, failed on its first run:** 12 and 25 histories with 453 calls. Both builds were refused, after 463 s with the compilation of the engine and after 113 s. So no call was replayed | `untrusted/core_round.py run` on the unchanged submission e5cf7464daa9c522, with the archive 242076f373dcb5fb | 3a1acdc49 |
| Copies of these two contracts without the lines named on the [page on the round](docs/pair-round.md#the-third-pair), and these lines as properties | `scripts/core.py build` and `scripts/core_property.py` | 3a1acdc49 |
| All 453 calls on the copies without the four lines, after the round | `untrusted/core_round.py run` on the changed copies 4e1e977a9b1e4f2c, with the archive 242076f373dcb5fb | 3a1acdc49 |
| The third pair again, unchanged, on the repaired engine: both verify, 453 calls and 7 refused deployments agree | `untrusted/core_round.py run` on the submission e5cf7464daa9c522, with the archive 3e47c46c3362c276. Before that with the archives 826c5c9604bfff55 and 8c4a8a81b53aaae3 | 533e1899a. Before that: 108c356be and 6e295e9ee |
| Ten branches on different arguments, also with a root after them: 868 and 4,299 s. Eight with a root: 1,070 s. Six with a root: 235 s. Earlier: 1,381, 3,883, 1,562 and 234 s, before that 942, 5,269 and 1,182 s | `scripts/core.py build` on four threads, on machines with other load | 108c356be. Not repeated on 533e1899a: these runs take about two hours and only show how long such a proof can take. Earlier: 6e295e9ee, before that 6964cdb67, the eight 7b11fe8ea |
| Eleven such branches, and ten with two roots, refused after 9 and 18 s | `scripts/core.py build` | 533e1899a |
| The second pair again, unchanged, on the repaired engine: both verify, 420 calls and 13 refused deployments agree. The market took 29 minutes to build and 28 to verify, most of it for one path | `untrusted/core_round.py run` on the submission 0b8eecd78b672447, with the archive 826c5c9604bfff55. Before that with the archive 8c4a8a81b53aaae3 | **Pending.** So far: 108c356be. Before that: 6e295e9ee |
| The second pair, failed on its first run: 17 and 20 histories with 420 calls. Both builds refused, after 350 s with the compilation of the engine and after 4,402 s | `untrusted/core_round.py run` on the unchanged submission 0b8eecd78b672447, with the archive 0726079f74010cdf | e6b08aa1d |
| The trial pair again, unchanged, on the repaired engine: both verify, 440 calls and three refused deployments agree | `untrusted/core_round.py run` on the submission ed6bb19f1736cf84, with the archive 826c5c9604bfff55. Before that with the archives 652f4f847f8f4978, 242076f373dcb5fb and 8c4a8a81b53aaae3 | **Pending.** So far: 108c356be. Before that: 115e90086, 3a1acdc49 and 6e295e9ee. First run, with the market refused: 5276be175 |
| Gas of all five contracts | `bench/core_packages.py --build` with the packages of `uniswap-v1` (a8c63c69cbf2b732) and of `three-pool` (c1540c055d27a344). All 877 values are as on e6b08aa1d, 3a1acdc49 and 6e295e9ee | **Pending.** So far: 108c356be |
