# Reuse of arguments and memory in a local token

[MarketStack](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketStack.json) includes `"optimization": "auto-stack"`. The [MarketStackTopic](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketStackTopic.json) uses a more compact client and `providers.stackWindows` option. For each pair with [old profiles](../packed/README.md), client bytes and call forecast are saved. In both new builds, the supplier has the same bytes. The forecast is based on the first history, taking into account the calls involved. The second history is played on the same images. Both histories were known in development.

## Comparison on Cancun

| Project | Deploy's four-star roles | Calls 1 | Amount 1 | Calls 2 | Amount 2 |
|---|---:|---:|---:|---:|---:|
| MarketMemory | 911067 | 2831441 | 3742508 | 5380554 | 6291621 |
| MarketPacked | 907827 | 2831594 | 3739421 | 5383734 | 6291561 |
| MarketStack | 907179 | 2831182 | 3738361 | 5382807 | 6289986 |
| MarketPackedTopic | 892703 | 2832644 | 3725347 | 5390317 | 6283020 |
| MarketStackTopic | 892055 | 2832232 | 3724287 | 5389390 | 6281445 |
| Solar m08-t13 | 955660 | 2841129 | 3796789 | 5395088 | 6350748 |
| solc m29-t53 | 1549830 | 2869059 | 4418889 | 5471677 | 7021507 |
| Lithe m01-t01 | 1144345 | 2867241 | 4011586 | 5486162 | 6630507 |

The token creation code has shrunk from 474 to 473 bytes, runtime from 430 to 429. The savings on three deployments amounted to 648 gas. Compared to Packed, the cost of calls decreased by 412 gas in [first](gas.tsv) and 927 [second](../holdout/stack/gas.tsv). Cheaper became 50 63 and 114 117 receipts, the rest have not changed. In [StackTopic](../stack-topic/gas.tsv) and [second-story](../holdout/stack-topic/gas.tsv) the same savings relative to PackedTopic. For the already deployed project, the calls in the second history are still cheaper on 2253 gas from MarketMemory.

In [methodization](by_method.tsv), a pair with the lowest total cost of calls in the corresponding [series](../entry/README.md) is selected for each external compiler. MarketStack had Solar losses on `quoteX` and `quoteY` quotations in 22 and 11 gas on call, respectively, and on `totalShares` in 3 gases. Only 8 of the 63 and 60 of the 117 receipts. The solc and Lithe don’t have cheaper receipts in these pairs. [Tracing](routing.tsv) shows the cost of method selection and reentrancy protection. Stack and Packed are the same.

## Separate verification of the supplier

[47 Direct Requests](../../token_compilers/strict/requests.json) to the token includes zero transfers, matching addresses, bounces, and unlimited permissions. [Gas on every request](provider.tsv) is measured in Anvil. It uses suppliers from the first history pairs, without re-selecting the settings for these 47 operations. This gas is not added to the price of the project.

| Method | Change from Packed to call | Change from Solar t13 to call |
|---|---:|---:|
| approve | −14 | −1 |
| balanceOf | −3 | −1 |
| allowance | 0 | −40 |
| totalSupply | 0 | −10 |

Stack has 190958 deployments, 1458426 gas calls. Solar has 198709 and 1459773, respectively. All four cases where the call is more expensive than Solar, fall on `transferFrom` with unlimited allowance. Three successful calls cost the 52 more gas, a failure due to a lack of funds on the 44. Static calls, responses, events and status are checked. The constructor input contains exactly one argument for all implementations. In the presence of an extra suffix, differences are possible. For additional direct requests, a separate check of the exact value in Lean was not performed.

## What has changed in the compiler

After selecting the layout, [optimizer](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/fixed_stack.py) saves the index reading argument on the stack through DUP1, reuses the sizes of the two recorded memory words when calculating the keys, and tries to embed the output of the event and Boolean response instead of moving to a common code. Only local entry points are considered. Routing mode and selector order are maintained. As the estimated cost of deployment increases, the original option is retained. For an erroneous index with non-zero high bits, a failure after DUP1 costs 3 more gases. Such a request is checked separately in the regression test.

Lean checks the bytes and exact value of two histories on each profile in native mode. In the first 63 receipt and 112 nested calls, in the second 117 and 313. For these histories, the conditions for admission and separation of keys have been verified. The general theorem retains Linked.lean’s premises about locality, activation, query tolerance, and key sharing. All measurements were made on Cancun. Lithe compiles for Prague.

## Reproduction

In the [baseline](../README.md) environment from the root of the project

```sh
for image in MarketPacked MarketStack MarketStackTopic
do
  python3 -B scripts/hence_alpha.py build "examples/fixed/$image.json" ".work/$image" --engine project --trust native
  python3 -B bench/project_auto.py "$image" ".work/$image" --check
done
base=bench/results/project_market/stack
python3 -B bench/project_methods.py --stack | diff "$base/by_method.tsv" -
python3 -B bench/project_entry.py MarketStack .work/MarketStack | diff "$base/routing.tsv" -
python3 -B bench/project_entry.py MarketStack .work/MarketStack --provider-baseline .work/MarketPacked | diff "$base/provider.tsv" -
PATH="$PWD/.work/bench:$PATH" FIXED_LEAN=1 FIXED_ANVIL=1 python3 -B scripts/test_fixed_packed.py
```

The test tests another contract with the send method and the usual debiting of the allowance even at the maximum value. Various storage biases, direct returns from the method and failures when replacing DUP1 are also checked. Accurate measurements require a repository-listed version of Anvil with Cancun prices.
