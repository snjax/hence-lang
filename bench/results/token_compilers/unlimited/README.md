# Skipping writes for unlimited allowances

On the [47 direct Token calls](../strict/requests.json), the `--skip-unlimited` option reduces call gas in all five Fixed profiles tested. **Deployment fees for 47 calls don’t pay off on any profile.** With a uniform forecast from 20% zero transfers, calls become cheaper on 432, and deployment costs more on 1 734 gas. The option remains off by default.

In [DSL](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/Token.lean), the `-= n unless max` record retains the maximum allowance. Normally, a code computes a new value and writes it down, even if it matches the one it read. With the option, the code after reading distinguishes between the final allowance and the maximum. At the maximum, he immediately goes to write off the balance. Balance check, event, response, and revert are retained if funds are scarce.

## Two series on the Anvil Cancun

In the [feed-in](strict.tsv) 36 successes and 11 failures. In [control](positive.tsv), seven zero transfer sums are replaced by one. It was 34 success and 13 failure. In both series, the same images are measured. Each amount includes one deployment and 47 transactions, including gas returns. Reads are sent in transactions.

| Fixed | Runtime, byte | Deployment | Initial calls | Sum | Control calls | Sum |
|---|---:|---:|---:|---:|---:|---:|
| pairs20 | 453 | 196 150 | 1 421 347 | 1 617 497 | 1 479 711 | 1 675 861 |
| pairs20_skip | 460 | 197 662 | 1 421 009 | 1 618 671 | 1 479 258 | 1 676 920 |
| stack0 | 429 | 190 958 | 1 458 426 | 1 649 384 | 1 475 974 | 1 666 932 |
| stack0_skip | 437 | 192 688 | 1 458 017 | 1 650 705 | 1 475 565 | 1 668 253 |
| stack20 | 447 | 194 848 | 1 418 511 | 1 613 359 | 1 476 898 | 1 671 746 |
| stack20_skip | 455 | 196 582 | 1 418 079 | 1 614 661 | 1 476 364 | 1 672 946 |
| uniform0 | 429 | 190 958 | 1 458 404 | 1 649 362 | 1 475 952 | **1 666 910** |
| uniform0_skip | 437 | 192 688 | 1 457 995 | 1 650 683 | **1 475 543** | 1 668 231 |
| uniform20 | 447 | 194 848 | 1 418 489 | **1 613 337** | 1 476 876 | 1 671 724 |
| uniform20_skip | 455 | 196 582 | **1 418 057** | 1 614 639 | 1 476 342 | 1 672 924 |

In each pair, only the option of skipping the record changes. Indices 0 and 20 set the expected percentage of zero transfers. [pairs20](../pairs/README.md) and uniform use 50 call prediction with equal weighting methods. For stack, we take the 43 forecast and the weight from [MarketStack](../../project_market/stack/inputs.json). [MarketSized](../../project_market/sized/inputs.json) has the same token. Uniform uses the same optimizations as stack. All settings are saved in [inputs.json](inputs.json). Scenarios were known before measurements.

In stack0, each of the four `transferFrom` calls saved 116 gas with a maximum, including a failure when there was a shortage of funds. The remaining 14 rose in price in the amount of 55 gas. All other methods have kept the price. With such savings and no additional costs for final allowances, the difference for the deployment of gas to 1 730 would pay off on 15 calls with a maximum.

In uniform20 at zero sum, a separate branch already skips the work with the permission. In the original series, the `transferFrom` saved 316 gas in total. Due to the change in layout, `approve` also fell on 98, `balanceOf` and `transfer` by 9 gases each. On the holdout run, the same bytes save 534 gas on calls. The total cost of the 1 200 gas is higher.

## Comparison with other compilers

The booth reassembles [98 variants](../strict/settings.tsv) and checks 57 for different bytecode pairs on both series. In the table for each compiler, one assembly is selected for the lowest amount and separately one for the price of calls. Full results on selected images, including the cheapest deployments and previous Market vendors, are available in [totals.tsv](totals.tsv).

| Series | Compiler | By the amount | Deployment | Calls | Sum | On call. | Calls |
|---|---|---|---:|---:|---:|---|---:|
| Reference | Fixed | uniform20 | 194 848 | 1 418 489 | 1 613 337 | uniform20_skip | 1 418 057 |
| | Solar | v50 | 200 221 | 1 419 046 | 1 619 267 | v56 | 1 418 290 |
| | solc | v48 | 274 314 | 1 430 509 | 1 704 823 | v57 | 1 427 344 |
| | Lithe | v37 | 208 818 | 1 420 916 | 1 629 734 | v37 | 1 420 916 |
| Control | Fixed | uniform0 | 190 958 | 1 475 952 | 1 666 910 | uniform0_skip | 1 475 543 |
| | Solar | v21 | 193 301 | 1 477 591 | 1 670 892 | v56 | 1 475 808 |
| | solc | v19 | 252 054 | 1 486 980 | 1 739 034 | v27 | 1 484 980 |
| | Lithe | v09 | 202 768 | 1 480 352 | 1 683 120 | v37 | 1 479 095 |

The original 47 calls in uniform20_skip are cheaper than Solar v56 on **233**. The Fixed is more expensive than the 11 for individual calls, including self-transfers. In the holdout run, the same assembly is more expensive than v56 per 534 gas. To win the 265 gas in the holdout run, you need another forecast, uniform0_skip. The results depend on the load. The amounts of two series with different profiles cannot be considered expenses of one expanded contract.

The [Comparison of Market suppliers](../../project_market/stack/provider.tsv) used the solc t53, Solar t13 and Lithe t01. The hashes of the creation and execution code are v27, v26 and v09. On the original series, the stack0 vs. Solar t13 had four losses, all with unlimited allowance. The stack0_skip 38 calls are cheaper and nine cost the same. At the same time, the sum of stack0_skip is more expensive than Solar v50 per 31 438 gas.

## How to reproduce

From the root repository on Linux x86-64

```sh
python3 -B bench/toolchain.py
python3 -B bench/token_unlimited.py --check
```

To update these tables, replace `--check` with `--write`. [Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/token_unlimited.py) uses API builds Fixed to customize the project, re-restores the certificate bytes without prompts, and runs Lean in `native` mode. `PairScope` is also checked to combine 47's original and seven modified queries. The proof covers the sharing of keys in this area. Global hash injectivity is not expected. Gas is taken from Anvil receipts, a formal verification refers to the behavior of bytecode Fixed.

As in [comparison](../README.md), all designers take extra bytes after the obligatory word. The stack0 run bytes and all prices are the same as the MarketStack. In the Fixed creation code, the length check is replaced from the exact to the minimum, so its hash is different. The constructor gives the creator 10²⁴ units without an event. Zero address, let's say. Revert returns empty data. Arguments, answers, events, state, and behaviors are compared in `STATICCALL`. Incorrect inputs and additional constructor checks are not included in 47 call gas. These are direct transactions of a local token without child calls.
