# Independent Auto cases for 985bae2a

Both models record accounting entries only. Token custody, fee settlement, external transfers, interest, oracles and liquidation are outside these models. The following commands are proposed DSL checks from this directory. These sources were written without running Hence.

```sh
hence prove StagedVault.hence --nondecreasing-ratio backing supply
hence prove ReserveCredit.hence --constant 'cash + loans'
```

Each table starts with a fresh deployment by A. Use distinct addresses A and B, no ETH and ordinary calls. Pass integer arguments as uint256 and account arguments as address. Read all listed getters after each call. A dash means success with empty output. Each revert must have empty data and preserve every listed value. Unlisted accounts stay zero.

## StagedVault

Deposits buy whole shares rounded down. An exit moves assets from backing to a personal claim at the current price. Exact cash requests burn shares rounded up and cannot burn the last share. Exact share exits round the cash down and may close the vault permanently. Collections settle claims at par, even after closure. Backing, supply and pending claims each have an independent cap of 10^18.

Totals are `activeAssets(), totalShares(), totalPending()`. Each holder column gives `sharesOf(address), claimOf(address)`.

| Sender and call | Result | Totals | A | B |
|---|---|---|---|---|
| A deploy | deployed | 29,11,0 | 11,0 | 0,0 |
| B deposit(1,0) | revert | 29,11,0 | 11,0 | 0,0 |
| B deposit(10,4) | revert | 29,11,0 | 11,0 | 0,0 |
| B deposit(10,3) | 3 | 39,14,0 | 11,0 | 3,0 |
| A requestCash(5,1) | revert | 39,14,0 | 11,0 | 3,0 |
| A requestCash(5,2) | 2 | 34,12,5 | 9,5 | 3,0 |
| B collect(1) | revert | 34,12,5 | 9,5 | 3,0 |
| B requestExit(4,0) | revert | 34,12,5 | 9,5 | 3,0 |
| B requestExit(2,6) | revert | 34,12,5 | 9,5 | 3,0 |
| B requestExit(2,5) | 5 | 29,10,10 | 9,5 | 1,5 |
| B collect(6) | revert | 29,10,10 | 9,5 | 1,5 |
| B collect(2) | - | 29,10,8 | 9,5 | 1,3 |
| A collect(5) | - | 29,10,3 | 9,0 | 1,3 |
| B requestExit(1,2) | 2 | 27,9,5 | 9,0 | 0,5 |
| A requestCash(26,9) | revert | 27,9,5 | 9,0 | 0,5 |
| A requestExit(9,27) | 27 | 0,0,32 | 0,27 | 0,5 |
| B deposit(10,0) | revert | 0,0,32 | 0,27 | 0,5 |
| A collect(27) | - | 0,0,5 | 0,0 | 0,5 |
| B collect(5) | - | 0,0,0 | 0,0 | 0,0 |

## ReserveCredit

A fixed fund keeps 50 of its 500 units in cash. Each account can owe up to floor(4 × pledge / 7). A draw charges ceil(principal / 40) to an external service, leaving the borrower the net amount and the debt at full principal. Anyone may pay down a named account. Only its owner can unlock collateral. Total collateral is capped at 10^15.

Totals are `pledged(), cashBalance(), totalDebt()`. Each borrower column gives `collateralOf(address), debtOf(address)`.

| Sender and call | Result | Totals | A | B |
|---|---|---|---|---|
| A deploy | deployed | 0,500,0 | 0,0 | 0,0 |
| A post(100) | - | 100,500,0 | 100,0 | 0,0 |
| B post(800) | - | 900,500,0 | 100,0 | 800,0 |
| A borrow(58,0) | revert | 900,500,0 | 100,0 | 800,0 |
| A borrow(1,0) | revert | 900,500,0 | 100,0 | 800,0 |
| A borrow(41,40) | revert | 900,500,0 | 100,0 | 800,0 |
| A borrow(41,39) | 39 | 900,459,41 | 100,41 | 800,0 |
| A unlock(29) | revert | 900,459,41 | 100,41 | 800,0 |
| A unlock(28) | - | 872,459,41 | 72,41 | 800,0 |
| B borrow(410,399) | revert | 872,459,41 | 72,41 | 800,0 |
| B borrow(409,398) | 398 | 872,50,450 | 72,41 | 800,409 |
| B repayFor(A,42) | revert | 872,50,450 | 72,41 | 800,409 |
| B repayFor(A,1) | - | 872,51,449 | 72,40 | 800,409 |
| A unlock(2) | - | 870,51,449 | 70,40 | 800,409 |
| A unlock(1) | revert | 870,51,449 | 70,40 | 800,409 |
| A repayFor(A,40) | - | 870,91,409 | 70,0 | 800,409 |
| A unlock(70) | - | 800,91,409 | 0,0 | 800,409 |
| B repayFor(B,409) | - | 800,500,0 | 0,0 | 800,0 |
| B borrow(40,39) | 39 | 800,460,40 | 0,0 | 800,40 |
| A repayFor(B,40) | - | 800,500,0 | 0,0 | 800,0 |
| B unlock(800) | - | 0,500,0 | 0,0 | 0,0 |

The two specifications have been rewritten since then, when the language became shorter. Their meaning is the same. `SHA256SUMS` belongs to the files that stand here. Commit 96c7211e0 has the files as the author froze them.
