# Contracts that the engine had not seen

Twelve specifications of common kinds of contracts. They were written on 24 December 2026 from the [guide](../../../docs/core-language.md) and the `Token.hence` it links to, before the engine was run on any of them. They measure how general the engine is, so do not change them to make a proof pass. [results.json](results.json) says what the engine does with each source now. `python3 -B untrusted/core_unseen.py` runs all of them and fails if one of them does something else, better or worse.

- `*.hence` are the contracts as they were first written.
- `adapted/` has a copy of the four that the reader refused. Only two kinds of lines differ: those that it refused, and fields that got the type `uint256` because the build asked for a limit.
- `second/` has eight more contracts, written when the engine already proved most of the first twelve. See [below](#second-set).
- `causes/` has a contract of a few lines for each cause of a failure. Its first line says what it shows. `StockPlusOne` and `ShareLessFee` come from the [vault of the rehearsal round](../round/Cellar/Cellar.hence). When a cause is repaired, copy the file to `tests/core/small`.

Build one with `hence build tests/core/unseen/Vesting.hence out`.

## First run and now

Commit 500f8bdd, 16 threads for four contracts at a time. The gas is the proved bound of the most expensive method and of the constructor. The last column is the state later on the same day, with four threads for each contract.

| Contract | Result | Time | Gas or cause | After the repairs |
| --- | --- | --- | --- | --- |
| Vesting | verified | 39 s | 39,596 and 279,047 | verified, 78 s |
| DutchAuction | verified | 25 s | 115,569 and 300,939 | verified, 53 s |
| NameRegistry | verified | 21 s | 48,701 and 214,063. No example call for `renew` and `give` | verified, 32 s, now with example calls of all methods |
| MultiSig, adapted | open | 24 s | `Queue` | verified, 55 s. Gas 73,068 and 335,266 |
| DeadlineEscrow, adapted | open | 14 s | `Queue`, and `held` needs a limit | verified, 33 s. Gas 157,460 and 142,770 |
| Raffle, adapted | refused | 1 s | `end` needs the type `uint256`. Then `Queue` | verified, 36 s. Gas 76,109 and 218,543. No example call for `reveal` |
| EnglishAuction | open | 29 s | `Leader`, then `TotalAndEnd` | verified, 69 s. Gas 116,691 and 377,215 |
| WrappedEther, adapted | open | 21 s | `supply` needs a limit. With `uint256` it is `MintTotal` | verified, 34 s. Gas 82,807 and 169,194 |
| PaymentSplitter | open | 252 s | at least `ThreeRecords`, `ShareLessTaken` | verified, 65 s. Gas 87,550 and 213,655 |
| YieldVault | open | 315 s | `BurnAtPrice`, in `redeem` only | verified in 275 s on 1e32d173, gas 106,266 and 818,158. On 94edaa8f `withdraw` runs out of its budget |
| StakingPool | open | 491 s | `FixedPoint`, `AddQuotient` | verified, 78 s. Gas 97,516 and 412,659 |
| Loan | no answer | 1500 s | `DebtOverTime`. Of its methods alone only `deposit` verifies | verified with `--clock 64`, 293 s. Gas 112,047 and 1,189,422. No example call for `liquidate` |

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
| Timelock | refused | `emit Cancelled(p)`: expected a number, found Payment | verified. Gas 117,169 and 363,034. No example call for `execute` and `setDelay` |
| Licences | refused | `emit Renewed(l, ...)`: expected a number, found Licence | verified. Gas 114,762 and 416,043 |
| JudgedEscrow | refused | `emit Closed(d, 0)`: expected a number, found Deal | verified. Gas 180,124 and 335,954. No example call for `rule` |
| TimedToken | refused | `relation allowed(Holder, Holder) {`: expected : | verified. Gas 70,631 and 307,435 |

What was repaired:

- A record stood for its key only when the key is an address. Now it does so for every type of key.
- A relation with several fields needed a colon before the brace, which the guide did not say. Now it is written like a record.

The engine itself was not changed between the two runs. The author knew the first set and had worked on the engine, so somebody from outside may meet more gaps of the language than this. `scripts/test_core_examples.py` plays the example calls of the reports on Anvil: all of them do what the source says, with the promised gas.
