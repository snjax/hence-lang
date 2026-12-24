# Contracts that the engine had not seen

Twelve specifications of common kinds of contracts. They were written on 24 December 2026 from the [guide](../../../docs/core-language.md) and the `Token.hence` it links to, before the engine was run on any of them. They measure how general the engine is, so do not change them to make a proof pass. A source here has no mark and no test expects it to verify.

- `*.hence` are the contracts as they were first written.
- `adapted/` has a copy of the four that the reader refused. Only the refused lines differ.
- `causes/` has a contract of a few lines for each cause of a failure. Its first line says what it shows. When a cause is repaired, copy the file to `tests/core/small`.

Build one with `hence build tests/core/unseen/Vesting.hence out --engine core`.

## First run

Commit 500f8bdd, 16 threads for four contracts at a time. The gas is the proved bound of the most expensive method and of the constructor.

| Contract | Result | Time | Gas or cause |
| --- | --- | --- | --- |
| Vesting | verified | 39 s | 39,596 and 279,047 |
| DutchAuction | verified | 25 s | 115,569 and 300,939 |
| NameRegistry | verified | 21 s | 48,701 and 214,063. No example call for `renew` and `give` |
| MultiSig, adapted | open | 24 s | `Queue` |
| DeadlineEscrow, adapted | open | 14 s | `Queue`, and `held` needs a limit |
| Raffle, adapted | refused | 1 s | `end` needs the type `uint256`. Then `Queue` |
| EnglishAuction | open | 29 s | `Leader`, then `TotalAndEnd` |
| WrappedEther, adapted | open | 21 s | `supply` needs a limit. With `uint256` it is `MintTotal` |
| PaymentSplitter | open | 252 s | at least `ThreeRecords`, `ShareLessTaken` |
| YieldVault | open | 315 s | `BurnAtPrice`, in `redeem` only |
| StakingPool | open | 491 s | `FixedPoint`, `AddQuotient` |
| Loan | no answer | 1500 s | `DebtOverTime`. Of its methods alone only `deposit` verifies |

What the language could not say:

- `invariant supply <= self.balance` in WrappedEther and DeadlineEscrow: an invariant cannot speak about the ether of the contract.
- `hash(secret)` in Raffle: there is no hash function.
- `view payments = Payment` in MultiSig: a view cannot return a whole record.
