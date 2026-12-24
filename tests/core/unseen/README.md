# Contracts that the engine had not seen

Specifications of common kinds of contracts. They were written on 24 December 2026 from the [guide](../../../docs/core-language.md) and the `Token.hence` it links to, before the engine was run on any of them. They measure how general the engine is, so do not change them to make a proof pass. [results.json](results.json) says what the engine does with each source now. `python3 -B untrusted/core_unseen.py` runs all of them and fails if one of them does something else, better or worse.

- `*.hence` are the contracts as they were first written.
- `adapted/` has a copy of the four that the reader refused. Only two kinds of lines differ: those that it refused, and fields that got the type `uint256` because the build asked for a limit.
- `second/` has eight more contracts, written when the engine already proved most of the first twelve. See [below](#second-set).
- `third/` has eight contracts of kinds that need more of the language and of the prover. See [below](#third-set).
- `causes/` has a contract of a few lines for each cause of a failure. Its first line says what it shows. `StockPlusOne` and `ShareLessFee` come from the [vault of the rehearsal round](../round/Cellar/Cellar.hence). When a cause is repaired, copy the file to `tests/core/small`.
- `earlier/` has `NextD`, an example of alpha.3 in the present notation. It divides by a value of five words, and the compiler refuses it. Four others verify by now and are in `examples/`.

Build one with `hence build tests/core/unseen/Vesting.hence out`.

## First run and now

Commit 500f8bdd, 16 threads for four contracts at a time. The gas is the proved bound of the most expensive method and of the constructor. The last column is the state of eb6cb421 on the same day, two contracts at a time.

| Contract | Result | Time | Gas or cause | After the repairs |
| --- | --- | --- | --- | --- |
| Vesting | verified | 39 s | 39,596 and 279,047 | verified, 60 s. Gas 39,596 and 279,047 |
| DutchAuction | verified | 25 s | 115,569 and 300,939 | verified, 51 s. Gas 115,569 and 300,939 |
| NameRegistry | verified | 21 s | 48,701 and 214,063. No example call for `renew` and `give` | verified, 28 s. Gas 48,701 and 214,063, with example calls of all methods |
| MultiSig, adapted | open | 24 s | `Queue` | verified, 45 s. Gas 73,068 and 335,266 |
| DeadlineEscrow, adapted | open | 14 s | `Queue`, and `held` needs a limit | verified, 57 s. Gas 157,460 and 142,770 |
| Raffle, adapted | refused | 1 s | `end` needs the type `uint256`. Then `Queue` | verified, 20 s. Gas 76,109 and 218,543 |
| EnglishAuction | open | 29 s | `Leader`, then `TotalAndEnd` | verified, 58 s. Gas 116,691 and 373,608 |
| WrappedEther, adapted | open | 21 s | `supply` needs a limit. With `uint256` it is `MintTotal` | verified, 35 s. Gas 82,807 and 169,194 |
| PaymentSplitter | open | 252 s | at least `ThreeRecords`, `ShareLessTaken` | verified, 47 s. Gas 87,550 and 213,655 |
| YieldVault | open | 315 s | `BurnAtPrice`, in `redeem` only | verified, 291 s. Gas 106,301 and 798,939 |
| StakingPool | open | 491 s | `FixedPoint`, `AddQuotient` | verified, 75 s. Gas 97,579 and 401,047 |
| Loan | no answer | 1500 s | `DebtOverTime`. Of its methods alone only `deposit` verifies | verified, 206 s on e76b47e2, without an option. Gas 112,047 and 1,189,422. Example calls of all methods since fb3b7e3d |

## Four more, for shares, rewards and fees

Written later on the same day from the guide alone, where the engine had needed the most repairs: a share price that grows, a reward for each unit, several rounding directions in one method, and fees on both sides. Before the first run two mistakes of the author were corrected: a `min ?` without a `let` in SavingsRate, and arguments of TwoFeePool with the names of enum members. The first run is that of commit 88ba5a00.

| Contract | Result | Time | Gas or cause | After the repairs |
| --- | --- | --- | --- | --- |
| ManagedFund | verified | 109 s | 98,643 and 455,513 | verified, 135 s |
| SavingsRate | verified | 105 s | 98,386 and 787,095 | verified, 98 s |
| Farm | refused | | The compiler names an operation `_timestamp` in a hint, which the prover does not know | verified, 279 s. Gas 155,238 and 755,726 |
| TwoFeePool | open | | 17 of 88 paths, all in `swap`. The prover does not solve `max ?` for an unknown that is subtracted | verified, 446 s. Gas 101,576 and 628,962 |

What the language could not say:

- `invariant supply <= self.balance` in WrappedEther and DeadlineEscrow: an invariant cannot speak about the ether of the contract.
- `hash(secret)` in Raffle: there is no hash function.
- `view payments = Payment` in MultiSig: a view cannot return a whole record.

## Second set

The first twelve are no longer unseen, because the engine was repaired until it proved them. So eight more kinds of contracts were written from the guide alone, and committed before anything was run on them (b1368184, 24 December 2026). The first run had 16 threads for four contracts at a time and a limit of 900 s.

**First run: four of eight verified.** The reader refused the other four, each with the line and the reason. The engine gave up on none.

| Contract | First run | Reason | After two repairs of the reader, source unchanged |
| --- | --- | --- | --- |
| Lottery | verified, 41 s | | verified. Gas 104,322 and 472,835 |
| BondingCurve | verified, 24 s | | verified. Gas 107,336 and 291,711 |
| Subscriptions | verified, 43 s | | verified. Gas 143,770 and 515,373 |
| Crowdfund | verified, 21 s | | verified. Gas 86,997 and 349,507 |
| Timelock | refused | `emit Cancelled(p)`: expected a number, found Payment | verified. Gas 117,169 and 363,034 |
| Licences | refused | `emit Renewed(l, ...)`: expected a number, found Licence | verified. Gas 114,762 and 416,043 |
| JudgedEscrow | refused | `emit Closed(d, 0)`: expected a number, found Deal | verified. Gas 180,124 and 335,954 |
| TimedToken | refused | `relation allowed(Holder, Holder) {`: expected : | verified. Gas 70,631 and 307,435 |

What was repaired:

- A record stood for its key only when the key is an address. Now it does so for every type of key.
- A relation with several fields needed a colon before the brace, which the guide did not say. Now it is written like a record.

The engine itself was not changed between the two runs. The author knew the first set and had worked on the engine, so somebody from outside may meet more gaps of the language than this. `scripts/test_core_examples.py` plays the example calls of the reports on Anvil: all of them do what the source says, with the promised gas. At first there were none for `execute` and `setDelay` of Timelock and `rule` of JudgedEscrow. Since fb3b7e3d every method has one.

## Third set

Eight kinds that need more: contracts that create or call each other, hidden bids, a price over time, votes with delegates, payments to many people. They were written from the guide alone and committed before anything was run on them (af5b0583, 24 December 2026). They ran once, with 16 threads for four contracts at a time and a limit of 1500 s.

**First run: two of eight verified.**

The second run was on fb3b7e3d with the same unchanged sources. The first two columns stay as the first run left them. Five of eight verified in it. With the later rules for a table key that is a choice, Governor verifies too (adf62cac), so **six of eight verify now.**

| Contract | First run | Reason | Second run, source unchanged |
| --- | --- | --- | --- |
| AveragePrice | verified, 98 s | | verified, 69 s. Gas 106,052 and 432,773 |
| OrderBook | verified, 122 s | | verified, 72 s. Gas 146,238 and 685,339 |
| Safes | refused | The contract that it creates needed a package of its own, which the guide did not say | verified, 48 s. Gas 206,334 and 354,181. `hence build` makes that package now |
| SealedBids | refused after 54 s | The search finds no creation that succeeds: two lengths have to lie between an hour and 30 days | verified, 35 s. Gas 149,965 and 483,998. The search finds one now |
| BasketSwap | refused | `ListBesideValue`: a fault of the compiler | verified, 801 s alone and 487 s in a run of all sources. Gas 409,327 and 428,241 |
| Council | refused | `CreatedAtOnce`: a constructor cannot create a contract | refused. This stays a limit of the beta, and the message names the line |
| Governor | open, 69 s | `ChosenEntry` in `unlock` and `delegate`, `LaterEnd` in `vote`. The other methods verify | open, the same three methods. Verified on adf62cac, 91 s. Gas 116,954 and 533,189 |
| BatchPayments | no answer | Eight payments, each of which can be left out, give 256 paths in one method. The time doubles with each payment: 48 s for four and 99 s for five, with 8 threads | refused after 8 s, for two reasons: the eight receivers can coincide in 4,140 ways, and there are up to 256 ways through the branches. The engine takes at most 1,024 cases for one method. This stays a limit of the beta |

`scripts/test_core_examples.py` plays the example calls of six of them on Anvil, all but Council and Safes, and they do what the sources say.

What the language could not say:

- A batch whose length the caller chooses. BatchPayments has eight lines, and unused ones are zero.
- A hash or a signature. SealedBids asks another contract for the hash, and its users have to trust that code.
