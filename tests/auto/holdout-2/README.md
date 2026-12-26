# Blind Auto evaluation for b7719caa

These are local accounting models. A payment, collateral movement or collection records a settlement agreed outside the model. Neither project transfers tokens, updates a price oracle or models interest. The following are predeclared expectations for independent verification.

## Requested checks

From this directory, with a fresh output directory outside the frozen inputs, run these checks. Each proof request is independent of the corresponding bytecode build.

```sh
out=$(mktemp -d)
hence prove ExitVault.hence --nondecreasing-ratio backing shares --out "$out/Backing.lean"
hence prove RevolvingMarket.hence --constant 'idle + standby + principal' --out "$out/Capital.lean"
hence build ExitVault.hence "$out/Vault" --engine auto
hence verify ExitVault.hence "$out/Vault" --engine auto
hence build RevolvingMarket.hence "$out/Market" --engine auto
hence verify RevolvingMarket.hence "$out/Market" --engine auto
hence prove ExitVault.hence --nondecreasing-ratio backing shares --out "$out/Backing.lean" --check --package "$out/Vault"
hence prove RevolvingMarket.hence --constant 'idle + standby + principal' --out "$out/Capital.lean" --check --package "$out/Market"
```

## EVM conventions

Start **each table** by deploying the stated contract from A with no arguments. A and B are any two distinct funded callers. Execute rows in order with zero ETH and sufficient gas. Check all listed getters after deployment and after each row. The getters take either no arguments or one ABI address. Each returns a single 32-byte unsigned integer. All action inputs and numeric results are ABI uint256. Use M = 2^256 − 1.

In the result column a number means success with that return value, `ok` means success with empty data and `revert` means REVERT with empty data. No call emits logs. A dash repeats the previous value. Every revert must preserve all storage. An untouched third account should read zero in all account getters.

## ExitVault

A subscription mints whole shares at the current active price. An exit burns shares immediately and fixes a claim in asset units. Claims stay in custody until collected, so they consume capacity but no longer back shares. Both conversions round down and reject dust. The requested non-dilution claim compares exact fractions. For any history from (B, S) to (B′, S′), require B × S′ ≤ B′ × S and S = 0 implies S′ = 0.

The pool tuple is `activeAssets(), totalShares(), unpaidAssets()`. Account tuples are `unitsOf(address), claimOf(address)`.

### Partial collection, isolated claims and final exit

| Call | Result | Pool | A | B |
|---|---|---|---|---|
| Deploy | success | 103,40,0 | 40,0 | 0,0 |
| B.subscribe(2,0) | revert | — | — | — |
| B.subscribe(19,8) | revert | — | — | — |
| B.subscribe(19,7) | 7 | 122,47,0 | — | 7,0 |
| B.queueExit(8,0) | revert | — | — | — |
| B.queueExit(4,11) | revert | — | — | — |
| B.queueExit(4,10) | 10 | 112,43,10 | — | 3,10 |
| A.collect(1) | revert | — | — | — |
| B.collect(4) | ok | 112,43,6 | — | 3,6 |
| B.queueExit(3,7) | 7 | 105,40,13 | — | 0,13 |
| A.queueExit(40,105) | 105 | 0,0,118 | 0,105 | — |
| B.collect(14) | revert | — | — | — |
| B.subscribe(50,1) | revert | — | — | — |
| A.collect(105) | ok | 0,0,13 | 0,0 | — |
| B.collect(13) | ok | 0,0,0 | — | 0,0 |
| A.subscribe(103,1) | revert | — | — | — |

### Custody ceiling with unpaid claims

| Call | Result | Pool | A | B |
|---|---|---|---|---|
| Deploy | success | 103,40,0 | 40,0 | 0,0 |
| A.queueExit(8,20) | 20 | 83,32,20 | 32,20 | — |
| B.subscribe(M,0) | revert | — | — | — |
| B.subscribe(898,1) | revert | — | — | — |
| B.subscribe(897,345) | 345 | 980,377,20 | — | 345,0 |
| B.subscribe(3,1) | revert | — | — | — |
| A.collect(2) | ok | 980,377,18 | 32,18 | — |
| B.subscribe(2,0) | revert | — | — | — |
| A.collect(1) | ok | 980,377,17 | 32,17 | — |
| B.subscribe(3,1) | 1 | 983,378,17 | — | 346,0 |

## RevolvingMarket

A credit line reserves pool liquidity before any draw. The full line is secured at a maximum 60% loan-to-value ratio using a fixed one-to-one valuation. Repayment restores that borrower's drawing power. Trimming frees unused capacity for the market and can release excess collateral independently. The requested accounting claim conserves all 100 lending units across uncommitted cash, reserved cash and drawn principal. The source places an upper bound on capital, so the claim also has to rule out losses.

The pool tuple is `freeCash(), reservedCash(), totalDebt(), totalLines(), totalPledged()`. Account tuples are `collateralOf(address), lineOf(address), debtOf(address)`.

### Competition for liquidity and revolving credit

| Call | Result | Pool | A | B |
|---|---|---|---|---|
| Deploy | success | 100,0,0,0,0 | 0,0,0 | 0,0,0 |
| A.expand(11,7) | revert | — | — | — |
| A.expand(11,6) | ok | 94,6,0,6,11 | 11,6,0 | — |
| B.expand(200,95) | revert | — | — | — |
| B.expand(157,94) | ok | 0,100,0,100,168 | — | 157,94,0 |
| A.draw(7) | revert | — | — | — |
| A.draw(4) | ok | 0,96,4,100,168 | 11,6,4 | — |
| B.draw(94) | ok | 0,2,98,100,168 | — | 157,94,94 |
| B.repay(95) | revert | — | — | — |
| A.trim(3,4) | revert | — | — | — |
| A.trim(2,5) | revert | — | — | — |
| A.trim(2,4) | ok | 2,0,98,98,164 | 7,4,4 | — |
| A.repay(3) | ok | 2,3,95,98,164 | 7,4,1 | — |
| B.draw(1) | revert | — | — | — |
| A.draw(3) | ok | 2,0,98,98,164 | 7,4,4 | — |
| A.repay(4) | ok | 2,4,94,98,164 | 7,4,0 | — |
| A.trim(4,7) | ok | 6,0,94,94,157 | 0,0,0 | — |
| B.repay(94) | ok | 6,94,0,94,157 | — | 157,94,0 |
| B.trim(94,157) | ok | 100,0,0,0,0 | — | 0,0,0 |

### Collateral ceiling and per-account rounding

| Call | Result | Pool | A | B |
|---|---|---|---|---|
| Deploy | success | 100,0,0,0,0 | 0,0,0 | 0,0,0 |
| A.expand(M,1) | revert | — | — | — |
| A.expand(1000,1) | ok | 99,1,0,1,1000 | 1000,1,0 | — |
| B.expand(2,1) | revert | — | — | — |
| A.trim(0,998) | ok | 99,1,0,1,2 | 2,1,0 | — |
| A.trim(0,1) | revert | — | — | — |
| A.trim(1,2) | ok | 100,0,0,0,0 | 0,0,0 | — |
| A.expand(9,5) | ok | 95,5,0,5,9 | 9,5,0 | — |
| B.expand(1,1) | revert | — | — | — |
| A.expand(1,1) | ok | 94,6,0,6,10 | 10,6,0 | — |
| A.trim(0,0) | revert | — | — | — |
| A.draw(0) | revert | — | — | — |

The two specifications have been rewritten since then, when the language became shorter. Their meaning is the same. `SHA256SUMS` belongs to the files that stand here. Commit 96c7211e0 has the files as the author froze them.
