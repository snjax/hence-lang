# Two quotes with an external balance reading

[RemoteQuotes](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/RemoteQuotes.lean) gets one reserve from its vault, the other through `balanceOf(address)`. The contract only calculates prices. Exchange of assets and the issuance of shares are not included in this experiment.

## gas cost on Cancun

| Profile with minimum amount for each compiler | Bytes of creation / runtime | Deployment | Six calls. | Totally. |
| --- | ---: | ---: | ---: | ---: |
| Fixed | 331 / 279 | 158 984 | 184 758 | 343 742 |
| Solar gas/1 | 363 / 286 | 160 956 | 184 689 | 345 645 |
| Lithe Prague | 406 / 335 | 171 400 | 185 691 | 357 091 |
| solc viaIR/1 | 557 / 413 | 189 378 | 185 490 | 374 868 |

The Fixed saves 1 972 gas while producing a relatively better Solar result. The sum of six individual calls is dominated by Solar gas/200 with 184 521 gas. Fixed spends more on 20 for each `quoteIn` and 59 more for each `quoteOut`. A minimum of solc for six calls is 185 220 gas. The profile with the lowest cost of creation may differ from the cheapest on calls.

[All results.](gas.json) includes the prices of individual transactions on Anvil receipts, including calldata, tool versions, image hashes, and the price of a child call. In each series, both methods are invoked with arguments 1, 10 001 and 1 000 002. The local reserve is equal to 997, the token balance is equal to 1 000 003. Creation and replenishment of a common token are excluded. Every call comes in its own transaction. On all routes, the same token spends 2 273 gas reading the balance.

## Comparison conditions

* [Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/remote_quotes.py) compares eight solc settings, eight Solar and one Lithe. The matching pairs of bytecode creation and runtime are measured once. Solc and Solar compile [Solidity common source with manually optimized arithmetic on Yul](../../fixed_profile/RemoteQuotes.sol). Solc has CBOR metadata turned off. [Lithe](../../fixed_profile/RemoteQuotes.lithe) is targeting Prague. The execution of all measured paths is checked on Cancun.
* In the track of each successful operation, addresses, arguments, results, reading the lock through `TLOAD`, one `STATICCALL` and no record are checked. The lock key in Lithe is equal to 2, in other versions is equal to 0. Additional checks for incorrect token responses and failures are performed separately from measurements.
* Measurement uses exact length constructor arguments. Fixed rejects the extra byte at the end, the rest of the implementations accept it. Equivalence of competitor implementations at all inputs is not proven.
* Lean verifies bytecode Fixed against DSL with an `native` trust profile. The certificate contains seven `native_decide` computations. For an external contract, ABI is verified and completion depends on `Coverage.SupportedSeries`. A token can return an arbitrary word. The truth of the reported balance does not follow from this certificate.

## Reproduction from the root of the project

```sh
python3 bench/toolchain.py
python3 scripts/hence_alpha.py build examples/fixed/RemoteQuotes.lean .work/Quotes --engine fixed --trust native
python3 scripts/hence_alpha.py verify examples/fixed/RemoteQuotes.lean .work/Quotes --engine fixed --trust native
python3 scripts/test_remote_quote_evm.py .work/Quotes
python3 bench/remote_quotes.py .work/Quotes > .work/quotes-gas.json
cmp .work/quotes-gas.json bench/results/remote_quotes/gas.json
```
