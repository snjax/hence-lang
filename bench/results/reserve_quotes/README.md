# Quotes with two consecutive ERC-20 reads

[ReserveQuotes](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/ReserveQuotes.lean) calculates the quotation according to the formula of a permanent work with a fee of 0.3%. For `sellX`, the contract first requests `balanceOf` from X, then Y. For the `sellY`, the order is reversed. Each request receives the address of the client. The contract only calculates the price.

## Measurements on Cancun

| The best compiler amount | Bytes of creation / runtime | Deployment | Six calls. | Totally. |
| --- | ---: | ---: | ---: | ---: |
| Fixed | 266 / 204 | 143 109 | 214 419 | 357 528 |
| Solar gas/1 | 305 / 222 | 147 453 | 214 728 | 362 181 |
| Lithe Prague | 350 / 271 | 157 929 | 216 213 | 374 142 |
| solc viaIR/1 | 486 / 309 | 167 823 | 215 322 | 383 145 |

[Receipts for each entry](gas.json) shows the gain of Fixed relative to the cheapest alternative on 4 344 gas deployment, 62 for each `sellX` and 41 for each `sellY`. With 997 and 1 000 003 reserves, 1, 10 001 and 1 000 002 were transmitted in each direction. The amount includes transaction data. The creation of tokens and replenishment of reserves are paid separately.

Both methods use a single piece of code. After checking the selector and the size of the calldata, each sends its slots numbers. Both `balanceOf` calls read the same argument from memory. The first answer replaces only the word with the selector. Lean checks both paths independently from actual bytes. With the `--expected-calls 100000` option, the compiler selects individual bodies and saves on transitions during a call. The table shows the usual assembly without a forecast.

## What exactly is verified

* The [Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/remote_quotes.py) uses eight solc settings, eight Solar and one Lithe. The same pairs of images are measured once. Solc and Solar compile [spring-off](../../fixed_profile/ReserveQuotes.sol). solc's metadata is disabled. [Lithe](../../fixed_profile/ReserveQuotes.lithe) generates code for Prague. On Cancun, only the tracks involved are checked.
* Each measurement begins with cold access. The order of calls, addresses, calldata, returned values, one reading of the lock, no record and events are checked. Both child calls spend on 2 273 gas. The locking key of Lithe is 2, the other 0.
* It uses the canonical length of the arguments. Fixed rejects the extra byte at the end, all reference builds accept it. Competitors' tests on Anvil don't prove the complete equivalence of their code.
* For Fixed, the creation and execution of DSL with seven `native_decide` computations has been verified. In the `abi-only` profile, any 32-byte response value is allowed. Completion requires an `Coverage.SupportedSeries`. Correctness of external token balances is not included in this certificate.

A separate `--link-token --funded` certificate links both reads to specific ERC–20 bytes. When performing [conditions for tokens and environment](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/README.md#sufficient-gas-for-erc20-calls), 14 530 is sufficient for a successful path at the input to `sellX` and 14 541 at the input to `sellY`. In a separate test with the sum of 257 and the reserves of 1 727 and 1 000 003, the Anvil consumed within the frame of the 14 515 and 14 526 gas, respectively. The base transaction fee and calldata cost are not included in these numbers.

## Reproduction

```sh
python3 bench/toolchain.py
python3 scripts/hence_alpha.py build examples/fixed/ReserveQuotes.lean .work/ReserveQuotes --engine fixed --trust native
python3 scripts/hence_alpha.py verify examples/fixed/ReserveQuotes.lean .work/ReserveQuotes --engine fixed --trust native
python3 scripts/test_reserve_quotes_evm.py .work/ReserveQuotes
python3 bench/remote_quotes.py .work/ReserveQuotes --contract ReserveQuotes > .work/reserve-gas.json
cmp .work/reserve-gas.json bench/results/reserve_quotes/gas.json
python3 scripts/hence_alpha.py certify examples/fixed/ReserveQuotes.lean .work/ReserveCertificate --engine fixed --link-token --funded --trust native
cmp .work/ReserveQuotes/runtime.hex .work/ReserveCertificate/package/runtime.hex
python3 scripts/test_fixed_funding.py .work/ReserveCertificate
```
