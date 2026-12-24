# Quotes and deals QuotedMarket on Cancun

The [Contract for DSL](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/QuotedMarket.lean) uses two ERC-20s. The `quoteX` and `quoteY` receive reserves through `balanceOf`. In the transaction, the price is considered by the actually credited amount of the input token. All variants have the same ABI, checking different addresses when creating and blocking nested calls, including reads. Fixed has 518 bytes, runtime 444.

| Gas on Anvil receipts | Fixed | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: |
| Deployment | 195 275 | 246 406 | 205 952 | 294 690 |
| 9 quotations | 314 509 | 315 303 | 314 715 | 319 074 |
| 9 Attempts to Exchange Exchange | 450 843 | 452 538 | 451 893 | 455 345 |
| Revert by an unknown selector | 22 287 | 22 209 | 22 198 | 22 208 |
| 19 calls | 787 639 | 790 050 | 788 806 | 796 627 |
| Creating and 19 Calls | 982 914 | 1 041 886 | 994 758 | 1 095 218 |

For each line, a minimum of **single-line** is selected. Therefore, the minimum amount may differ from the minimum amount. In all of the 18's public calls, including rejections, the Fixed proved to be cheaper. With an unknown selector, Fixed spends more Solar on 89. The total savings relative to Solar on this history was 11 844 gas.

Compared to the previous Fixed build (485 byte runtime), the common price calculation code has reduced runtime by 41 bytes. The creation has fallen in price on 8 870 gas. Eight quotations went up on the 21 unit of gas each, seven attempts to exchange — on 33. All 19 calls in total increased the price of 399 gas. With the creation of this history cost 8 471 gas cheaper.

## Conditions

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/measured_compilers.py) compares the 51 build variant, including Fixed, to 20 unique bytecode pairs. [Solidity](../../fixed_profile/QuotedMarket.sol) and [Lithe](../../fixed_profile/QuotedMarket.lithe) compare the loading of the second address before and after the first call. For Solidity, the option with the transfer of slots numbers is additionally checked. Versions of tools and hashes are given in [inputs.json](inputs.json). For the Lithe target fork Prague, the execution of all images is tested on the Anvil Cancun on these scenarios.

The prediction for an Fixed optimizer is equal to 100 calls distributed equally between the four methods. A separate history of 19 transactions is measured. Initial reserves after replenishment are equal to 1 000 and 2 000, allowances - according to 500. The first checks of revert go before replenishment. The amounts include the base transaction price and calldata. Deployment of tokens, replenishments and permissions are excluded. Verifications with additional contracts, including incorrect length answers, overflows, and attempts at nested reading, are not included in the measurement.

- [All builds.](settings.tsv) and [call-out](minima.tsv)
- [Gas for every image](gas.tsv) and [stage of successful transactions](phases.tsv)

## Reproduction

From the root of the repository with [tool](../../README.md) installed, build and compare with the saved results.

```sh
python3 -B bench/measured_compilers.py --quoted --check
```

You can also check [Obtain a certificate for two tokens](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/README.md#quotes-and-transactions) and check the same bytecode.

```sh
python3 -B bench/measured_compilers.py --quoted --package .work/MarketFlow/package --check
```

The table uses bytes of the base package with the `Coverage.SupportedSeries` assumption. For him, the report lists seven Lean Native facts. A separate `RoleLink.lean` certificate contains 16 facts Lean Native, taking into account the basics and links the client to a specific ERC-20 code. Sufficient gas estimates in the certificate refer to the entry into the call frame when the theorem premises are fulfilled. Compiler comparisons are limited by measured history.
