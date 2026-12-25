# Hence 0.1.0-beta.1, draft notes

**Draft of 25 December 2026. There is no beta release.** The owner decides whether and when this is published. The results and numbers on this page are from the second candidate, `e6b08aa1d`, or from an older commit where the [table of the runs](#where-the-numbers-come-from) names one. The third one, `3a1acdc49`, repairs the engine. **Most of them are not repeated on it yet.**

You write the protocol as mathematics in a `.hence` file. The compiler looks for an implementation, and Lean checks one theorem about the exact creation code and runtime code. You write no Lean and no loops.

## What is certified

The certificate of a package covers any number of transactions, with code of others before, between and during the calls. It says:

* A call that succeeds returns, stores and logs what the specification says.
* A call reverts only for a reason in the specification, if it has enough gas. The report lists these reasons for each method.
* Every method and the constructor have a gas bound that fits a transaction, 16,777,216 gas by default. The gas that called and created contracts use comes on top. A call after an upgrade needs more, and the report states that number as well.
* Two table entries share a storage slot only if two hashes collide. The report states a bound for the probability.
* An entry that the source does not allow during an external call reverts, views included.

[The trust page](docs/trust.md#what-the-theorem-says) has the exact list with the names in the theorem, and what it does not say.

All eleven [milestones](BETA.md#milestones) of the beta pass.

**The [independent round](#independent-round) has failed.** A new author wrote two contracts from the guide alone, and Hence refused both, although both specifications are right. So expect that it can refuse a right contract of yours as well. That is a gap in what it can prove, not a wrong proof.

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

How far this carries beyond them: the engine proved the runtime code of 112 of 115 smaller [specifications](examples) without any help, Limits, Token and ShareLedger among them. Six were written [from the guide of the version before this one, without running Hence](tests/auto), and all six are proved. The [state of the beta](docs/beta.md#how-general-the-engine-is) names the other three with the reasons.

How far this carries to a contract that nobody tried before:

| Contracts written from the guide alone | Verified on the first run | Verified now |
| --- | ---: | ---: |
| Twelve common kinds, such as a vault, a loan, an auction and a multi-signature wallet | 3 | 12 |
| Eight more common kinds, such as a lottery, a timelock and a bonding curve | 4 | 8 |
| Four for shares, rewards and fees, where the engine had needed most repairs | 2 | 4 |
| Eight harder kinds, such as a governor, a council, an order book and payments to many people | 2 | 6 |

All 32 were written [from the guide alone](tests/core/unseen/README.md), before the engine was run on them. In the set of four, two mistakes of the author were corrected before the first run. After the first runs the failures were repaired in general, with small examples and not for these contracts. Four contracts of the first set also needed a few other lines, because the language refused the old ones. Two contracts of the last set are left. They meet a limit of the beta and are refused at once, with the line and the reason. In one a constructor creates a contract ([example](tests/core/unseen/causes/CreatedAtOnce.hence)). The other pays up to eight people in one method, which makes more than 1,024 cases ([example](tests/core/small/TooManyGuests.hence)).

<a id="independent-round"></a>

### The independent round: failed

For the [independent round](docs/pair-round.md) an author who has not worked on the engine writes a share vault and a lending market from the guide. Both must build and verify unchanged. **Hence refused both on 25 December 2026, although both specifications are right.** The files were run once, and nothing was changed after they were opened.

* **The author** was an AI model of another vendor, which had not worked on Hence. It wrote the two contracts and what it expected of 453 calls in 37 histories. The files were sealed before any of us read them.
* **The review** was finished before anything was built. A second calculation, made without Hence, agrees with all expected results.
* **The market** had five open conditions of one kind. It has a line such as `invariant each a: Position, a.debt <= used` beside `invariant sum(Position.debt) = used`. The line is true, since it follows from the sum, but the engine does not find that proof. In a copy without its two lines of this kind the market verifies.
* **The vault** has such a line too, with five open conditions. In a copy without it Hence still refuses the vault, for another true line: `assets > supply || started == 0`. When a saver leaves with a part of the shares and of the prize, the engine does not show that some of the prize is left. The report names only one open condition for each path, so this second gap was hidden in the round. In a copy without both lines the vault verifies.

There is a way around both gaps: leave such a line out of the contract and prove it on its own with `hence prove`. For all four lines this works. The [limits](#limits) say more about the first gap.

**A check after the round, not a passed round:** we took these four lines out of copies and ran them with the same package and the same calls. Both copies verify, and all 453 calls give the expected results. Nothing else was changed:

```
// The vault
invariant each s: Saver, s.shares <= supply
invariant assets > supply || started == 0

// The market
invariant each a: Position, a.locked <= pledged
invariant each a: Position, a.debt <= used
```

**What was not as the [procedure](docs/pair-round.md) wants it:**

* The author and the reviewer were AI models, not people, and the reviewer has worked on this release.
* The author worked with the guide and with `hence explain` of the second candidate, `e6b08aa1d`. After the files were sealed we repaired the engine, because the second trial below had failed. The authors of the repairs had not seen the files. The reviewer had helped to narrow down one cause of that failure with small examples, the last of them written before reading the files. The round ran on the third candidate, `3a1acdc49`.
* The vault states `supply > 0 || assets == 0`, as the vault of the second trial does. The second candidate failed on that line there, and it would probably have failed on it here. After the repair it was not among the open conditions.
* The runs of the milestones were not yet repeated on the third candidate when the round began.
* The record of the freeze is on our own machine only. It was not published before the round.

<a id="trial-pair"></a>

### Two trials before it

**First trial.** An AI model that had read only the guide and has not worked on the engine wrote a share vault and a lending market, and the results that it expected of 440 calls. The vault verified on the first run, and all of its calls gave these results. The market was refused. We repaired the causes in general, with small examples. After these repairs both verify from the unchanged sources, and all 440 calls give the expected results. Building and checking the market took about an hour, with 14 paths at a time on a machine with 32 threads that other programs used too. We knew the contract by then, so this shows that the repairs work, not how Hence does with a contract that it has never seen.

**Second trial.** A new pair by the same model, with 420 calls in 37 histories, ran once on the second candidate. **Both contracts were refused,** the vault with five open conditions and the market with four. All nine are true, and both specifications are right. We repaired these causes in general too, which led to the third candidate. On it both contracts verify unchanged, and all 190 calls of the vault give the expected results. Those of the market are not replayed yet.

For your own contract the first runs are the better guide: 11 of 32. Their author also works on the engine, so you may meet more gaps than these runs did.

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

* **USDT, and other tokens that return nothing.** They cannot be used in our examples 3pool, Exchange, Vault and the market of Uniswap V1. Their interface demands an answer from `transfer` and `transferFrom`, so every payment reverts, already that of the first deposit. In your own contract write `bool?` for the answer in the `abi` section, as on the [language page](docs/core-language.md). These examples do not have it yet.
* **Tokens that keep a part of each transfer.** 3pool and Exchange book the full amount, so the books of the pool exceed its balance. In 3pool the last holder then cannot withdraw everything.
* **Promises about the ether of a contract.** An `invariant` or a `property` cannot mention `self.balance`. So a contract that holds ether for others, such as a wrapped token, an escrow, an auction or a splitter, cannot promise that its ether covers what it owes. You can still state the total that it owes, such as `invariant sum(Holder.balance) = supply`, and the certificate proves that every call changes this total and sends ether as the source says. Check the last step yourself: every payment out has to lower the total by at least the same amount, and nothing but a payment in may raise it.
* **What the language cannot say.** There is no hash function and no check of signatures, so a contract has to ask another one for them. A `permit` for a token cannot be written. A view returns values or single fields, not a whole record by its name. A list has a fixed length, such as `address[3]`. So callers cannot choose the length of a batch: it has a fixed number of lines, and unused ones are zero ([example](tests/core/unseen/third/BatchPayments.hence)). A token with many ids verifies, also if it sends a fixed number of them in one call ([example](tests/core/small/Items.hence)). But `safeBatchTransferFrom(address,address,uint256[],uint256[],bytes)` of ERC-1155 cannot be written, since its lists and its data have any length. No method takes or passes on data of any length, such as the `bytes` of a multisignature wallet. If a call to another contract reverts, the reason that it gave is lost, and your contract [reverts without data](docs/core-language.md#the-data-of-a-revert).
* **What a claim cannot say.** An `invariant` or a `property` speaks only about the fields of the contract. It cannot mention the balance of a token, the answer of a price source or the result of one call. `nondecreasing(...) except (settle)` leaves out every call of `settle`, not only some of them.
* **Large protocols take long.** The proof of 3pool as a whole has 943 paths and took 35 minutes and up to 11.5 GB of memory, with 12 paths at a time on a machine with 32 threads that other programs used too. It is one process, so more machines do not help.
* **Extra reasons to revert.** The report leaves out a reason to revert only if a proof shows that it is impossible. So a reason in the list may be impossible, too. For a `require` that a call can fail, being listed is what you expect. Reasons about the curve of a pool can stay although they may be impossible. In 3pool we believe this of eight. They concern the fee and the payment when somebody withdraws in one coin. One kind of reason needs a stored time that is later than the block. If the engine proves that no call gives this field a value later than its own block time, the report does not print the reason and only counts it: "Not shown: 1 reason that needs a block time before that of an earlier call". Such a reason can only occur if block times run backwards, for example on a test chain whose clock you set back. The engine has no such proof for the state after a call with `during` and for a version with `upgrade from`. With `--json` every reason without a proof has `"undecided": true`, and those that are only counted also have `"backwards": true`. The list never leaves out a reason that can occur while block times do not decrease.
* **Which reason a report names.** The size of the arguments and of the ether of a call is checked before the debits of the method. So the report can list that an amount does not fit such a call, although the debit would refuse the same transaction. A result of a method comes after the debits. A reason inside a `return` is shown with the line of the statement before it, or of the method head if there is none. The proof is not affected.
* **Explanation of a failure.** If a proof fails, the engine searches for example values that show why. The search ends after a few seconds, so on a busy machine the same failure can come with another example or with none. A certificate never depends on this.
* **Counters during a call.** A counter of new entries cannot overflow, because there are only 2^160 addresses to enter. The engine uses this argument only for methods that run while no call of the contract is open. If you allow such a method with `during`, the contract does not verify yet ([example](tests/core/small/GuestClaims.hence)).
* **Invariants that follow only from others.** Three kinds of true invariants are refused for now: a comparison of two sums that holds entry by entry, `shares == 0 || assets > 0` if any holder may leave with a part rounded down, and a rule about each entry beside `field = ?`. [Troubleshooting](docs/troubleshooting.md#a-condition-of-the-proof-is-open) shows how to write each of them so that it verifies.
* **A fee as the least number, on a part of the assets.** Take `gross = shares * assets / supply` and then `fee = min ? { fee * 10000 >= gross * 50 }`. If the method has not required before that the caller has these shares, the build can end without an answer. Put `require shares <= Holder(caller).shares` in front of it. The method would fail without them anyway when it takes them away.
* **One open condition for each path.** If a proof fails, the report names one open condition for each path of the code. There can be more behind it. So a contract can fail again, for another reason, after you have dealt with the first.
* **Libraries.** `--library ADDRESS` moves shared mathematics to a second contract, which has to stand at this address. The report says what you have to check about its account. A version that replaces another one cannot have a library.
* **Created contracts.** A constructor cannot create another contract ([example](tests/core/unseen/causes/CreatedAtOnce.hence)). A method that works only once can. A contract that another one creates cannot read the block time or call others in its constructor ([example](tests/core/small/MakerOfClocked.hence)).
* **Many cases in one method.** The engine proves each way through the branches of a method on its own, and each way in which entries that it changes can be the same. More than 1,024 cases are refused at once ([example](tests/core/small/TooManyGuests.hence)).
  * Each payment or branch that a call can leave out doubles the cases, and at least about doubles the time for the proof.
  * **Branches that compare different arguments take long,** such as `if k0 > 5 { require a <= b } else { require a <= c }`, since each of their ways is a proof of its own. Ten such branches in a row, the most that the limit allows, verified in 16 minutes on four threads that other programs used too. If a root is searched after them with a loop, eight verified in 20 minutes, and ten in an hour and a half with almost 13 GB of memory. Eleven are refused within seconds, with "there are 2048 ways through the branches in lines" and the lines. A method can also stay below 1,024 cases and still have more than 8,192 paths in the code, for example with ten branches and two roots. It is refused as well, with "there are more than 8192 paths through it". Ten branches that all compare the same number verified.
  * Paying into the accounts of eight people makes 4,140 cases, since any of them may be one person. In a contract that credits several accounts in one call and logs each amount that is not zero, four people verify in under three minutes and five are refused. Without the condition around the log, five verify as well. Such a contract also logs amounts of zero. Eight payments in one call verify if none of them stands under a condition.
  * Handle fewer people in one call, or let each of them claim.
* **Some formulas with very large intermediate results.** If the arguments are not limited, the build refuses these or gives no answer:
  * Three factors divided by two, such as `a * p * u / (q * v)` ([example](tests/core/formulas/ThreeByTwo.hence)). It verifies if the second divisor is a constant, as in `a * p * u / (q * 10^6)`, but that can take more than a minute.
  * A subtraction from a quotient that can exceed 2^256, if the result is multiplied again, such as `(a * b / s - m) * k` ([example](tests/core/formulas/QuotientLess.hence)). A reward per token with a running sum has this shape. We know no other way to write it yet.
  * A quotient less a number, times the same divisor, such as `(a / s - m) * s / 10^18` ([example](tests/core/formulas/QuotientTimesDivisor.hence)). A fee on the gain above the best value so far has this shape.
  * A product of two products, such as `(a * b) * (a * c)` ([example](tests/core/formulas/ProductOfProducts.hence)). Leave out the parentheses: `a * b * c * d / 10^18` verifies.
  * The third power of a product behind a division, such as `x * x * x / 10^18` with `x = a * b` ([example](tests/core/formulas/CompoundSeries.hence)).

  The [folder of these examples](tests/core/formulas) has 56 small contracts for the usual formulas of DeFi, such as fees, shares, interest, vesting and auctions. 48 of them verify. The other eight are marked `OPEN`.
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
* **Block times.** A contract that stores `now` plus a delay, or multiplies a time, can need `--clock N`. Its certificate then holds for block times below 2^N seconds. For a stored time a field of type `uint256` is enough.
* **Successful calls.** The report shows a successful call of each method, or `null` if the search found none. `null` does not mean that there is none. If the search finds no creation that succeeds, the build is refused until you name one with `--example`.
* **Older versions.** Packages, options and sources of 0.1.0-alpha.3 are not supported.
* **Creations.** The certificate covers creations with exactly the creation code of the package, whatever bytes follow it. It says nothing about a contract with the same runtime code that was created in another way.

## Gas

Hence does not win everywhere, and with large contracts it loses clearly. The calls of 3pool cost 39 % more gas than the best reference and its deployment 153 % more. For the market of Uniswap V1 it is 7 % and 78 %. The largest loss in a single call is 58.5 %, for adding one coin to 3pool. Hence is cheaper in 5 of 30 calls of 3pool and in 2 of 27 of the market.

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

| Single calls | Hence is cheaper | Hence costs more | Largest gain | Largest loss |
| --- | ---: | ---: | ---: | ---: |
| Uniswap V1 market | 2 of 27 | 25 of 27 | −273 (−0.5 %) in `transfer approved shares` | +10,787 (+13.2 %) in `tokenToTokenSwapOutput` |
| 3pool | 5 of 30 | 25 of 30 | −8,497 (−9.9 %) in `withdraw_admin_fees` | +52,629 (+58.5 %) in `add one coin` |

The factory has no reference. Its `createExchange` cost 1,337,545 gas, with the creation of the market. The frame of the factory used 124,070 of it, and its bound is 124,070.

Measured at `e6b08aa1d`. Every package was verified first, and no frame used more gas than its proved bound.

<!-- /gas-table -->

[The guide](docs/gas.md) says how this is measured. The differences have these reasons:

* **Token.** Most of the loss in the first history comes from transfers of zero: the reference skips the storage for them, and Hence does not.
* **Allocation** has no slot for `fees`, since [an invariant determines it](docs/core-language.md#state).
* **The market** reads the address of its token from the storage, and the references have it in the code. It contains its calls to other contracts once and not at every place. This makes the deployment cheaper and each call a little dearer, so it pays for a market with up to about 1,300 calls.
* **3pool** loses most. Hence gives every field a slot of its own, and the references keep several small values in one. This is most of the additional gas of an exchange. The rest is arithmetic, since each round of a search for a root needs more instructions. The deployment is dear because some large formulas stand in the code several times. To keep several small values in one slot is the first gas work planned after the beta.
* **The references of the market and of 3pool accept less** than the specification: the market refuses amounts from 2^122 on, and 3pool the times from 2^56 on. An equal contract would cost more. We did not measure how much.

The 1,300 calls and the shares of storage and arithmetic come from an earlier measurement, before the proofs of these two were complete.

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

To repeat the full check, run in a checkout `python3 -B untrusted/beta_ci.py jobs --candidate` for the list of suites, and then `python3 -B untrusted/beta_ci.py SUITE` for each of them. The [beta plan](BETA.md#release-gates) says what each one covers. The proof of 3pool as a whole is one process. On four processors of our own machine, as many as one of GitHub has, the job `core-three-pool-1` with this proof took 74 minutes and 8.9 GB of memory, measured on `115e90086`. We have not run it on GitHub itself.

## Where the numbers come from

**For the draft only, to be removed before publication.** The commits below are those of the runs. Only those with `3a1acdc49` are of the third candidate.

| Number | Run | Commit |
| --- | --- | --- |
| Faulty variants, all rejected: Limits 34, Token 35, ShareLedger 35, Pot 39 | `untrusted/core_suite.py --milestone ID` for each milestone as a whole | e6b08aa1d |
| The same for PriceFeed 20, the shops 29, 31 and 32, and Savings 38 and 57 | The same command | e6b08aa1d |
| The same for Lender 52 and NestedOffer 42 | `untrusted/core_suite.py --milestone reentrancy` as a whole, 94 together | e6b08aa1d |
| 112 of 115 smaller specifications | `scripts/core_corpus.py` | e6b08aa1d |
| All twelve unseen contracts, three on the first run | The [table](tests/core/unseen/README.md) of the unseen contracts | 500f8bdd and eb6cb421, Loan without an option at e76b47e2 |
| The second set: four of eight on the first run, all eight after two repairs of the reader | The [second set](tests/core/unseen/README.md#second-set) on the same page | b1368184 and 4c671381 |
| Four more: two of four on the first run, all four after repairs | The same page | 88ba5a00 and 5e17d070 |
| The third set: two of eight on the first run, six after repairs | The [third set](tests/core/unseen/README.md#third-set) on the same page | af5b0583 and adf62cac |
| All 32 unseen contracts again, each with its recorded result | `untrusted/core_unseen.py`, 57 sources: these contracts, four with a few other lines, and small ones for the causes of the failures | e6b08aa1d |
| Rules of the examples, tried as properties: 631 in 541 sources, none worse than recorded | `tests/core/spec/test_claims.py` | 3a1acdc49 |
| Faulty variants of the exchange of 3pool, 41 rejected | `untrusted/core_suite.py --milestone slice` in four parts in the clean container, 42 of 42 checks, packages afa595464305b804 | 3a1acdc49 |
| Faulty variants of the Uniswap market, 177, and of its factory, 42, all rejected | `untrusted/core_suite.py --milestone uniswap-v1` in six parts, 221 of 221 checks, packages a2bca48dacd6fc45 | 3a1acdc49 |
| 3pool as a whole: 37 methods, 943 paths, 226 of 226 checks with 224 rejected variants. The complete proof took 35 minutes, 12 paths at a time | `untrusted/core_suite.py --milestone three-pool` in eight parts, packages 1acdb8836b6099f0 | e6b08aa1d |
| Exchange without `certified`, and also with `bool?` for tokens that return nothing | `scripts/core.py build` on two changed copies of the source, one line and four lines. Their faulty variants were not run | 115e90086 |
| **The independent round, failed:** 12 and 25 histories with 453 calls. Both builds were refused, after 463 s with the compilation of the engine and after 113 s. So no call was replayed | `untrusted/core_round.py run` on the unchanged submission e5cf7464daa9c522, with the archive 242076f373dcb5fb | 3a1acdc49 |
| Copies of these two contracts without the lines named in the text, and these lines as properties | `scripts/core.py build` and `scripts/core_property.py` | 3a1acdc49 |
| All 453 calls on the copies without the four lines, after the round | `untrusted/core_round.py run` on the changed copies 4e1e977a9b1e4f2c, with the archive 242076f373dcb5fb | 3a1acdc49 |
| Ten branches on different arguments, also with a root after them: 942 and 5,269 s. Eight with a root: 1,182 s | `scripts/core.py build` on four threads | 6964cdb67, the eight 7b11fe8ea |
| Eleven such branches, and ten with two roots, refused after 8 and 18 s | `scripts/core.py build` | 3a1acdc49 |
| The second trial, failed: 17 and 20 histories with 420 calls. Both builds refused, after 350 s with the compilation of the engine and after 4,402 s | `untrusted/core_round.py run` on the unchanged submission 0b8eecd78b672447, with the archive 0726079f74010cdf | e6b08aa1d |
| The trial pair: 23 and 22 histories with 440 calls, three refused deployments | `untrusted/core_round.py run` on the unchanged submission ed6bb19f1736cf84, with the archives 652f4f847f8f4978 and 242076f373dcb5fb. First run, with the market refused: 5276be175 | 115e90086, repeated on 3a1acdc49 |
| Gas of all five contracts | `untrusted/beta_ci.py core-gas` in the clean container, with the packages of `uniswap-v1` above and of `three-pool` (b9970767c84cd024). All 877 values are as on e6b08aa1d | 3a1acdc49 |
