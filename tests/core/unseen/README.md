# Contracts that the engine had not seen

Specifications of common kinds of contracts. They were written on 24 December 2026 from the guide of beta.1 and the `Token.hence` it links to, before the engine was run on any of them. They measure how general the engine is, so do not change them to make a proof pass. [results.json](results.json) says what the engine does with each source now. `python3 -B untrusted/core_unseen.py` runs all of them and fails if one of them does something else, better or worse.

- `*.hence` are the contracts as they were first written.
- `adapted/` has a copy of the four that the reader refused. Only two kinds of lines differ: those that it refused, and fields that got the type `uint256` because the build asked for a limit.
- `second/` has eight more contracts, written when the engine already proved most of the first twelve. See [below](#second-set).
- `third/` has eight contracts of kinds that need more of the language and of the prover. See [below](#third-set).
- `forms/` has 65 small contracts, one for each way of writing shares, fees and rounding. See [below](#small-forms).
- `redundant/` has 23 small contracts with an invariant that follows from the others. See [below](#rules-that-follow-from-others).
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

- `invariant supply <= self.balance` in WrappedEther and DeadlineEscrow: an invariant cannot speak about the ether of the contract. Now it can, and `WrappedEther.hence` is verified as it was first written.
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
| BatchPayments | no answer | Eight payments, each of which can be left out, give 256 paths in one method. The time about doubles with each payment | refused after 8 s, for two reasons: the eight receivers can coincide in 4,140 ways, and there are up to 256 ways through the branches. The engine takes at most 1,024 cases for one method. This stays a limit of the beta |

`scripts/test_core_examples.py` plays the example calls of six of them on Anvil, all but Council and Safes, and they do what the sources say.

What the language could not say:

- A batch whose length the caller chooses. BatchPayments has eight lines, and unused ones are zero.
- A hash or a signature. SealedBids asks another contract for the hash, and its users have to trust that code.

## Small forms

Each of these contracts has a few methods and the invariants that an author would write. They show the formulas of vaults and loans at their edges: the last holder leaves, nothing is owed any more, somebody gives to an empty pool. The second set puts two roundings one after the other, for example a fee in front of a share formula, and adds minimum and maximum, decimals, limits in percent, and prices and releases that follow the time. The third set has tokens around the formulas, two or three accounts in one call that can be the same, roles, a pause, and records that are closed.

They were written from the guide between two candidates, when the last holder of a vault had just been found open. The author had worked on the engine. Each set ran once with 90 s for each contract.

| Set | Engine | First run |
| --- | --- | --- |
| 24 forms | e6b08aa1d | 15 verified, one rightly refused, 8 without a proof |
| 24 forms | the same with the first two repairs below | 23 verified, one without a proof |
| 16 forms, with 150 s | the same | 15 verified, one without a proof |

What the runs found:

- **The last holder.** Who holds all `n` shares takes `n * a / n`, and the proof did not see that this is `a`. Six forms: AverageCost, ClaimAll, FeeBehind, FloorOut, PoolOut, RepayAll. Repaired (e1ac5f89c).
- **A fee rounded up by a division in front of a share formula.** FeeFront. Repaired (1897201cc).
- **A fee rounded up by `min ?` behind a share formula.** FeeOwner found no answer as first written. With one more condition at the start of the method, that the holder has these shares, it verifies on e74eb62a3. FeeOwnerLate is the form as first written, and it verifies since 96351f74b. If nothing in the method bounds the amount, as in `causes/FeeOnQuotient`, which has no holders at all, it verifies on bcf92737d. No call of that contract can succeed, because its supply is always zero, so the report shows none. With `(x * rate + 9999) / 10000` instead it verifies without the condition as well.
- **There and back.** `x` into shares and back at the same price is no more than `x`. RoundTrip, and `causes/ThereAndBack` in seven lines. Repaired (40fa7b9ca).
- **A choice inside of `max ?`,** as in the first deposit of a vault. It turned up when the forms were written once more with unknowns. `causes/ChoiceInUnknown` shows it. Repaired (0634f6936). With a fee taken before the choice, as in `causes/FeeThenChoice`, it stayed open for longer. That verifies now as well.
- **A least number of a field, and then a payment that depends on whether the field is zero,** as in an auction with a least step that pays the last bidder back. BidSteps, and `causes/LeastBid`. Repaired (8a1528e30).
- **Claims about several accounts, one of them stored in a field.** `hence build` verified TransferFee and LiquidationReward, but `hence prove` gave no answer for the same rules. Repaired (98e493a22).

64 of the 65 forms here verify. **ExactOut is wrong on purpose:** after a gain the last shares can go for a part of the assets. The build refuses it and shows such a call. So its entry in `results.json` is `open`, and that has to stay. ExactOutRight has the condition that is missing.

Six sources differ from the first draft. FeeOwner has the condition named above. ExactOut and ExactOutRight got the method `gain`: without it assets and shares were always equal, so no sequence of calls could reach the state that the build shows. In Classes nobody could get junior shares, so `leaveJunior` could never succeed, and a method was added after the first run. TransferFee and LiquidationReward had a record as a field, as in `state treasury: Holder`, and `treasury.shares += fee` is refused with "only state can be assigned". They store the address now and write `Holder(treasury).shares += fee`. The first run came after that.

`scripts/test_core_examples.py` plays the example calls of all of them on Anvil, and they do what the sources say.

## Rules that follow from others

An author may write an invariant as documentation although it follows from the rest. With `sum(Holder.shares) == supply`, for example, no holder has more than `supply`. Such a rule was refused in a contract that is right, so 26 contracts with such rules were written on 25 December 2026: tokens, vaults, fees, staking, vesting and members. The author had worked on the engine. Random calls from the constructor on broke no rule in any of them.

| Engine | Verified | Refused |
| --- | --- | --- |
| 3a1acdc49 | 16 | 10 |
| 54909f1d1 | 20 | 6 |
| 2796c84cb | 21 | 5 |

`redundant/` has the ten that were refused in the first run, and 13 smaller contracts that separate the causes. Each of them is right, so a refusal is a gap of the engine:

- **One entry is at most the sum,** also after another entry and the sum have fallen. BalanceBelowSupply, NoHolderWithoutSupply, TwoStakes, VaultWorth, and in a few lines EntryBelowSum, EntryOrEmpty, CountedMembers, EntryWithBonus, EntryTimesPrice, TwoRulesForOne. Repaired, all of them verify on 54909f1d1.
- **Two sums over one map.** If each part is at most its whole, so are the sums. Locked, VestingMany, PaidBelowIncome, Members, and in a few lines PartsBelowWholes and NoMembersNoShares. Repaired, all of them verify. PartsWithRest stores the difference too and verified before. `hence prove` still has no proof for these six. The numbers that the search finds there break another invariant before the call, so the command does not show them.
- **Two named entries together are at most the sum,** if the caller can be one of them. TwoBalances, NamedMint, NamedTransfer. Repaired (d46141db6).
- **A part of the shares takes only a part of the assets.** So something is left as long as there are shares. VaultBothWays and PartLeavesSome were open at first, and only ProperPart, where the last share cannot be taken, verified. Repaired: `s - n = 0` is now also read as `s ≤ n`.
