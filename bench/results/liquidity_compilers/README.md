# Liquidity, quotes and transactions on Cancun

[LiquidityMarket](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/LiquidityMarket.lean) combines eight methods. The two ERC-20s serve as reserves. The third, with a fixed release, is transmitted to the pool in advance. When liquidity is introduced, the pool issues shares from this reserve, when withdrawn, it receives them back. The stake meter is stored in the pool itself. This scheme limits the number of shares and requires a separate replenishment before the first successful `seed` call.

| Gas on Anvil receipts | Fixed | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: |
| Deployment | 338 427 | 448 999 | 343 803 | 536 089 |
| 23 Attempts to deposit or withdraw liquidity | 1 204 415 | 1 210 625 | 1 208 058 | 1 213 715 |
| 4 Attempts to Exchange | 230 170 | 230 654 | 230 128 | 232 056 |
| 4 reads | 118 470 | 118 788 | 118 361 | 119 667 |
| 12 successful calls | 894 347 | 897 766 | 896 906 | 902 219 |
| 19 failures | 658 708 | 662 301 | 660 056 | 663 219 |
| All 31 calls. | 1 553 055 | 1 560 067 | 1 556 973 | 1 565 438 |
| Deployment and 31 call | 1 891 482 | 2 010 322 | 1 900 776 | 2 101 527 |

Each amount is taken for one best build for the entire line. It is impossible to add the minimums of individual groups to obtain an overall minimum. Compared to the Solar `v24`, the Fixed saves the 5 376 gas on deployment and the 3 918 on calls, with just 9 294 gas. Of the savings on 3 643 calls, gas accounts for liquidity operations. When selecting the best customization of competitors separately for each call, Fixed wins 27 times and loses on two quotes and two rejected exchanges.

## Where the difference comes from

In Fixed, the creation code takes 1 114 bytes, the executable code is 999. The Solar `v24` has 1 143 and 1 023 bytes. The difference in 24 bytes saves 4 800 gas by saving executable code. Transfer of the creation code costs 536 less gas, the execution of the constructor - on 38. Together with the three arguments, the creation code takes 38 words from Fixed and 39 to Solar with rounding up. That's another 2 gas savings.

[Stage breakdown](phases.tsv) shows the gas of the pool itself in successful calls before the gas returns. Columns `toCall1`...`toCall5` end immediately after the next call of the token. `finish` shows the remainder before exiting the pool. To check the receipt, `marketExecution` must be added `erc20Execution`, the base transaction cost, and calldata, and then subtract `refund`.

- In `addLiquidity`, Fixed consumes less gas per 493 than Solar `v24`. From the second token’s answer to the balance until the end of the first transfer, the pool spends 429 gas against 572, on the next transfer 203 vs 381.
- In `removeLiquidity`, the savings on the execution of the pool is 406 gas each time. When the last share is removed, the return on gas is also less on 82, so the difference in receipts is reduced to 324.
- Building the Solar `v29` consumes less gas on the 42 on four exchange attempts. In successful `sellX` and `sellY`, the Fixed saves 12 gas, and wastes 33 more gas on failures. On the `sellX` failure, the `v24` assembly is cheaper by another 10 gas.
- On four reads, the Solar `v29` saves the 109 gas. In `quoteX`, Fixed spends more gas on 53 until the end of the first reading, 4 less in the second and 54 more after it. Compared to the best setting for each quote, the difference is 103 gas in favor of Solar in both directions.

## What checks the stand

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/liquidity_compilers.py) collects the 51 variant and measures the 30 of different bytecode pairs. In [Solidity](../../fixed_profile/LiquidityMarket.sol) and [Lithe](../../fixed_profile/LiquidityMarket.lithe), the moment of loading the address of the second token changes when calculating the price. For Solidity, the option with the transfer of slots numbers is added. Lithe compiles for Prague. All measurements were made on the Anvil Cancun. The Fixed forecast is equal to 100 calls with the same weight of methods.

For each build, [scripture](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_liquidity_market_evm.py) starts on a clean network. Two vendors deposit and take liquidity, exchange tokens in both directions, completely empty the pool and reopen it. After each call to the pool, balances, permits and the number of shares are checked. The statuses, responses, events, order and content of the enclosed calls, including gas spent by tokens, are verified. The gas provided to the child call may vary. Receipts include base cost and calldata. The amounts do not include the deployment of tokens, their replenishment and issuance of permits.

Outside of the measured history, overflows, incorrect share token responses, reverts, and attempted nested calls of all eight methods are checked. There is a difference in processing the incorrect input of the constructor. If you assign one zero byte to three addresses, Fixed rejects the creation, the rest of the builds accept it. The `constructor_suffix` field in [inputs.json](inputs.json) captures this result. When measuring, the constructor always gets exactly three addresses. Script checks do not prove the equivalence of builds on arbitrary inputs.

- [Settings and sizes](settings.tsv)
- [All pool receipts.](gas.tsv)
- [Minimums by compiler](minima.tsv)

## Reproduction

From the root of the repository with [tool](../../README.md) installed, build with re-check the results.

```sh
python3 -B bench/liquidity_compilers.py --check
```

You can separately obtain a certificate for [three-part](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/LiquidityMarket.rules) and compare the bytes of the basic package with the same report.

```sh
python3 -B scripts/hence_alpha.py certify examples/fixed/LiquidityMarket.lean .work/LiquidityFlow \
  --engine fixed --trust native --expected-calls 100 --rules examples/fixed/LiquidityMarket.rules
python3 -B bench/liquidity_compilers.py --package .work/LiquidityFlow/package --check
```

The stand checks the base package with the `Coverage.SupportedSeries` assumption. For him, the report lists seven Lean Native facts. A separate `RoleLink.lean` certificate with 18 facts Lean Native creates and validates the `certify` command. Translations require a predetermined bytecode of three tokens, matching their storages to the model, and separating the used keys. The rules for making reserves apply to `sellX` and `sellY`. In successful `addLiquidity` and `removeLiquidity`, the [`LiquidityHistory`](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/RoleLiquidity.lean) rules link the amount of each transfer to the responses of the two tokens and the number of shares before the call. The contribution is rounded up, the payment is down. The stand doesn't double-check the `RoleLink.lean`.

In the scenario, there are no direct transfers of the shares already given back to the pool bypassing `removeLiquidity`, which does not reduce the `supply` counter.
