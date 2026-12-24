# Contracts that the engine had not seen

Specifications of common kinds of contracts. They were written on 24 December 2026 from the [guide](../../../docs/core-language.md) and the `Token.hence` it links to, before the engine was run on any of them. They measure how general the engine is, so do not change them to make a proof pass. [results.json](results.json) says what the engine does with each source now. `python3 -B untrusted/core_unseen.py` runs all of them and fails if one of them does something else, better or worse.

- `*.hence` are the contracts as they were first written.
- `adapted/` has a copy of the four that the reader refused. Only two kinds of lines differ: those that it refused, and fields that got the type `uint256` because the build asked for a limit.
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
