# Memory size when working with a pair of addresses

[MarketMemory](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketMemory.json) includes `"optimization": "auto-memory"`. This is an [Guard](../guard/README.md) profile with a new token optimization. The [MarketMemoryTopic](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketMemoryTopic.json) includes the same reception in a more compact layout through the `providers.sizeKeys`. The forecast takes into account the calls of the first history, including the invested ones. The second history uses the same bytes. Both histories were available during development.

The compiler uses the fact that two words of the key are written in a row from zero bias. After the first MSTORE, the MSIZE instruction gives 32 to write the second address, after the second gives 64 to KECCAK256. From the same number, the `64 << 155 = 1 << 161` key tag is obtained. When recording an event, MSIZE returns 64 after hashing and 0 in the hashless branch, including zero translation with a debit skip. Therefore, the same code is suitable for the common end of the two paths. In particularly frequent methods, the optimizer can still choose an PUSH21 with a ready-made tag instead of a shift. When evaluating this choice, he takes into account that the shifted MSIZE costs 8 gas and takes 4 bytes.

The Lean checks the 0x59 byte and gets the size from the words recorded in memory. The maximum depth of the stack and the price of the instruction in 2 gases are also checked. Only a verified set of operations is allowed for reading. In the SharePool and Tickets test, swapping the 155 shift to 154 results in a failure to verify DSL compliance, even when all other hash code is the same.

## Cancun

| Image | Deploy's four-star roles | Calls 1 | Amount 1 | Calls 2 | Amount 2 |
|---|---:|---:|---:|---:|---:|
| MarketGuardTopic | 897893 | 2832657 | 3730550 | 5387411 | 6285304 |
| MarketMemoryTopic | 895943 | 2832490 | 3728433 | 5387158 | 6283101 |
| MarketGuard | 913017 | 2831607 | 3744624 | 5380806 | 6293823 |
| MarketMemory | 911067 | 2831441 | 3742508 | 5380554 | 6291621 |
| Solar m08-t13 | 955660 | 2841129 | 3796789 | 5395088 | 6350748 |
| solc m29-t53 | 1549830 | 2869059 | 4418889 | 5471677 | 7021507 |
| Lithe m01-t01 | 1144345 | 2867241 | 4011586 | 5486162 | 6630507 |

In each Fixed pair, the client’s bytes match, the token code has shrunk from 438 to 435 bytes. Three deployments of the token saved 650 gas. The new layout cut costs for the 41 of the 63 receipts of the first series and the 56 of the 117 of the second. The rest of the receipts haven't changed. The sum of calls was reduced by 166 and 252 gas in Memory and 167 and 253 in MemoryTopic. Compare [Memory](gas.tsv), [Memory in the second series](../holdout/memory/gas.tsv), [MemoryTopic](../memory-topic/gas.tsv) and [MemoryTopic in the second series](../holdout/memory-topic/gas.tsv).

### Where is the Solar more expensive?

For each pair of [baseline](../entry/README.md), the same compiler images are taken in the [first](../frontier/receipts.tsv) and [second](../holdout/gas.tsv) series. In the difference columns, a positive number means an additional expense per direct call.

| Method | Calls 1 and 2 | Memory minus Guard | Memory minus Solar m08-t13 | Of these, the search for a method |
|---|---:|---:|---:|---:|
| approve | 10 and 8 | −4 | +58 | +43 |
| allowance | 2 and 2 | −3 | +27 | +22 |
| transfer | 4 and 3 | −1 | +13 | 0 |
| TotalShares from the client | 2 and 0 | 0 | +3 | +13 |

The [Tracing](routing.tsv) confirmed the same cost of finding the method as the [Entry](../entry/routing.tsv). The order of comparisons takes into account the summoned calls. In the first series of 130, 69 token calls fell on `balanceOf` and 27 on `transferFrom`. For them, the search is cheaper than Solar, respectively, on 22 and 45 gas. In the second series, in the same order of comparisons, 229 and 43 from 327 were used. [Summary of methods](by_method.tsv) shows separately successful calls and reverts. Memory vs. Solar is more expensive than 18 and 13 receipts, respectively. Against the Lithe it is more expensive only to approve on the 14 gas, against the solc there are no more expensive receipts in this sample. The MemoryTopic has a lower total due to the deployment price, while the Solar 24 and 73 receipts, including both quotes, are more expensive. These numbers refer to the selected images and series.

## Reproduction

In the [baseline](../README.md) environment from the root of the project

```sh
for image in MarketMemory MarketMemoryTopic
do
  python3 -B scripts/hence_alpha.py build "examples/fixed/$image.json" ".work/$image" --engine project --trust native
  python3 -B bench/project_auto.py "$image" ".work/$image" --check
done
python3 -B bench/project_methods.py --memory | diff bench/results/project_market/memory/by_method.tsv -
python3 -B bench/project_entry.py MarketMemory .work/MarketMemory | diff bench/results/project_market/memory/routing.tsv -
python3 -B scripts/test_pair_replay.py
FIXED_ANVIL=1 python3 -B scripts/test_fixed_move_layout.py
```

In native mode, Lean checks the client, token and exact gas of the two finite histories. Anvil reproduces both histories with observational and measurement verification. For the general theorem, Linked.lean’s conditions for creating, activating, localizing direct inputs, covering and separating keys are retained.
