# Shares of two suppliers in PoolShares

The [PoolShares](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/PoolShares.lean) stores each owner’s share in the pool itself. There are two ERC-20 external contracts. The first installment releases as many shares as the first token. Further, for a given number of shares, each contribution is rounded up, and each payment is down. You cannot withdraw more of your balance or get a zero payout.

| Gas on receipts Anvil Cancun | Fixed | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: |
| Deployment | 313 253 | 426 228 | 318 162 | 479 514 |
| 23 Attempts to deposit or withdraw liquidity | 1 140 867 | 1 146 461 | 1 143 537 | 1 148 558 |
| 4 Attempts to Exchange | 230 258 | 230 698 | 230 136 | 232 116 |
| 7 reads | 194 682 | 195 393 | 194 556 | 196 533 |
| 15 successful calls | 936 963 | 940 206 | 938 652 | 944 167 |
| 19 failures | 628 844 | 632 346 | 629 729 | 633 016 |
| All 34 calls | 1 565 807 | 1 572 552 | 1 568 381 | 1 577 303 |
| Deployment and 34 call | 1 879 060 | 2 002 663 | 1 887 098 | 2 058 119 |

Each line selects the best compiler setting for the entire group. The Solar has the lowest total value given by `v56`. Compared to this build, the Fixed saves 4 909 gas on deployment and 3 129 on calls, a total of 8 038. On some calls, the best build of the Solar `v61` is inferior to the Fixed to the 2 574 gas. In terms of deployment, Fixed is cheaper than solc by 123 603 gas and Lithe by 179 059. If you choose the best setup among all competitors separately for each call, the Fixed wins 19 times and loses in 15 cases.

## What Affects the Results

- In Fixed, the creation code takes 1 064 bytes without arguments, the executable code takes 990 bytes. The Solar `v56` has 1 101 and 1 011 bytes. The difference in 21 bytes brings Fixed the gas saving of 4 200 on saving the code. The difference in the cost of transmitting the creation code is 652 gas, rounding the length to words adds another 2. The Fixed itself is cheaper than the 55 gas.
- Direct share addressing helps Solidity. In Solar, replacing `mapping` from `v26` to `uint256[2**160]` from `v56` reduces executable code from 1 044 to 1 011 bytes. The index is `uint160(owner)`. This gives the same slots as the Fixed.
- In the successful `addLiquidity` and `removeLiquidity`, the Fixed reads four different keys once. The Solar `v61` has six reads on deposit and five reads on withdrawal. Each successful contribution from Fixed is cheaper on 424 gas, each withdrawal before gas return is cheaper on 230. With full output, the return on Fixed is less on 46, so the difference in receipts is 184.
- On four exchange attempts, the Solar `v61` saves the 122 gas. Every successful exchange Solar has is cheaper by 8, rejected by 53. On seven reads, the same build wins the 126 gas. Successful `quoteX` and `quoteY` Fixed more expensive on 101 and 112, respectively, rejected `quoteX` more expensive on 49. Both `totalShares` calls are cheaper on 23 gas each, both `balanceOf` on 45.

The [Breakdown](phases.tsv) shows successful calls. Columns `toCall1`...`toCall5` end immediately after the next call of the token, `finish` denotes the remaining area. To get the receipt amount, `marketExecution` must be added to `erc20Execution`, the base transaction value and calldata, then subtract `refund`. Column `repeatedSloads` counts each reading of the same key after the first in a single pool call.

## Checked out

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/liquidity_compilers.py) checks 99 settings and runs 63 unique code pairs for creation and execution. For each [Solidity](../../fixed_profile/PoolShares.sol) compiler, both storage schemes and three ways of loading reserve addresses are checked. [Lithe](../../fixed_profile/PoolShares.lithe) uses two download options to compile Prague. All bytecodes are executed on Cancun. In Fixed, the prediction is equal to 100 calls with equal weights of nine methods.

[History.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_pool_shares_evm.py) re-deploys both tokens for each build. Two vendors contribute liquidity, exchange tokens, exit the pool completely and reopen it. The rounding boundaries, exchange limits, lack of shares and revert of the already held debit in case of failure of the second token are checked. The stand compares results, events, balances, shares, permits and attached calls, including their actual cost. Different volumes of gas transferred are allowed. The creation and preparation of tokens are excluded from the results, the costs of the tokens themselves when circulating from the pool are included. Reading methods are measured as individual transactions.

Outside the measurement, checks are made for blocking reentrancy to all nine methods, overflows in calculating both contributions, and incorrect ABI inputs. All builds reject shortened constructor arguments and non-zero senior bits of addresses. There is a difference in the processing of additional data. [Design specification Fixed](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/Timed.lean) requires exactly 64 bytes for two addresses. [Generator](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/constructor.py) compares `CODESIZE` to the length of the creation code plus 64. If you attribute a zero byte, Fixed rejects the creation, the rest of the builds accept it. In [inputs.json](inputs.json), this is reflected in the `constructor_suffix` field. Additionally, we checked the `ff` suffix and the third word with the address. Same result. All 62 builds that received this data set the expected executable code and stored the first two addresses. When measured, exactly two addresses are transmitted. Matching the results on this history does not prove equivalence on arbitrary inputs.

- [Settings and sizes](settings.tsv)
- [Pool receipts](gas.tsv)
- [Minimums by compiler](minima.tsv)

## Reproduction

From the root of the repository with [tool](../../README.md) installed, run the Fixed rebuild check.

```sh
python3 -B bench/liquidity_compilers.py --pool-shares --check
```

For a separate [rules of interaction with tokens](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/PoolShares.rules) check, you can first obtain a certificate, then verify its basic package.

```sh
python3 -B scripts/hence_alpha.py certify examples/fixed/PoolShares.lean .work/PoolLinked \
  --engine fixed --trust native --expected-calls 100 --rules examples/fixed/PoolShares.rules
python3 -B bench/liquidity_compilers.py --pool-shares --package .work/PoolLinked/package --check
```

The booth checks the Fixed base pack with the seven facts of Lean Native and the assumption of `Coverage.SupportedSeries`. The `certify` command verifies a separate `RoleLink.lean` certificate with 16 facts Lean Native. Specifically, for a successful [`seed`](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/RoleSeed.lean), it associates two confirmed `transferFrom` calls with the issue of shares to the caller's account. Zero output up to `seed` allows for non-zero reserves. To interpret the transfers, you need a given bytecode of both tokens, the correspondence of their storage models and the separation of the used keys.
