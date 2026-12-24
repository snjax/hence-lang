# Contracts that the engine had not seen

Twelve specifications of common kinds of contracts. They were written on 24 December 2026 from the [guide](../../../docs/core-language.md) and the `Token.hence` it links to, before the engine was run on any of them. They measure how general the engine is, so do not change them to make a proof pass. [results.json](results.json) says what the engine does with each source now. `python3 -B untrusted/core_unseen.py` runs all of them and fails if one of them does something else, better or worse.

- `*.hence` are the contracts as they were first written.
- `adapted/` has a copy of the four that the reader refused. Only two kinds of lines differ: those that it refused, and fields that got the type `uint256` because the build asked for a limit.
- `causes/` has a contract of a few lines for each cause of a failure. Its first line says what it shows. `StockPlusOne` and `ShareLessFee` come from the [vault of the rehearsal round](../round/Cellar/Cellar.hence). When a cause is repaired, copy the file to `tests/core/small`.
- `earlier/` has five examples of alpha.3, rewritten in the present notation, that the engine does not verify yet. `Checks`, `Clock`, `Flash` and `Pool` leave conditions open. `NextD` divides by a value of five words, and the compiler refuses it. These five were known when the engine was built. When one verifies, move it to `examples/`.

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
| Loan | no answer | 1500 s | `DebtOverTime`. Of its methods alone only `deposit` verifies | verified, 206 s on e76b47e2, without an option. Gas 112,047 and 1,189,422. No example call for `liquidate` |

What the language could not say:

- `invariant supply <= self.balance` in WrappedEther and DeadlineEscrow: an invariant cannot speak about the ether of the contract.
- `hash(secret)` in Raffle: there is no hash function.
- `view payments = Payment` in MultiSig: a view cannot return a whole record.
