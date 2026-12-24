# Placing the LOG3 topic early

The [MarketTopic](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketTopic.json) uses the same contracts, weights and options as the [MarketLeanOps](../compact/README.md), with one `providers.earlyTopic` add-on. The option extends the layout search from `compactIndexed`. When multiple methods use common LOG3 and respond to `true`, some methods may put a topic on the stack just below the size and bias of the data. Such branches jump over the SWAP2. The DUP displacements for both key words in memory change in concert, the event remains after SSTORE. This project saved the **3 gases to approve**. The bytecode provider takes the same 438 bytes. The rest of the receipts haven't changed.

| History. | Deployment | Calls | Totally. | Savings over MarketLeanOps |
|---|---:|---:|---:|---:|
| [63 transactions](gas.tsv) | 899189 | 2832689 | 3731878 | 30 |
| [117 transactions](../holdout/topic/gas.tsv) | 899189 | 5387435 | 6286624 | 24 |

## Comparison of methods

`project_methods.py` compares line-by-line saved receipts and compares the amounts with the `settings.tsv` tables. For each compiler and each series, one published pair is used with the minimum sum of calls in a given series. The names of the options are indicated in the table cap. Expenditure is grouped by method and status. The `losses` columns show how many individual MarketTopic receipts are more expensive than the corresponding variant. Successful calls and failures are preserved. The MarketTopic profile is based on the first history. Quotes are included in both series as paid transactions.

| Series | Method | Gas overflow per receipt relative to Solar |
|---|---|---:|
| Both | approve | 62 |
| Both | allowance | 52 |
| First first | totalShares | 99 |
| First first | seed upon revert | 26 |
| First first | quoteY | 6 |
| Second | transfer | 14 |
| Second | quoteX | 72 |
| Second | quoteY | 61 |

In the second 60 series of 73, the more expensive receipts fall on quotes. By tracing Anvil of the original MarketLeanOps, whose client remained unchanged, from the input to the first JUMPDEST of the selected branch inclusively, 259/281 of the gas is consumed from the quoteX/quoteY, Solar m08-t13 of 93. The point of entry into the branch is selected for diagnosis. By this point, different implementations have already managed to perform different checks, in particular, we have here the reading of the lock. In this case, each of the two nested balanceOf reads consumes 2213 against 2232 gas. In direct approval and allowance, 100 and 144 gases are consumed before entering the branch against 72 and 115. Each next linear search step costs 22 gas. Reducing the total output of LOG3 does not eliminate these costs. The final losses against Solar are still 20 from 63 and 73 from 117. Against solc are 2 and 0, against Lithe 13 and 8.

## Reproduction

From the root of the repository with an installed set of compilers from [comparison](../README.md) run

```sh
python3 -B scripts/hence_alpha.py build examples/fixed/MarketTopic.json .work/MarketTopic --engine project --trust native
python3 -B bench/project_auto.py MarketTopic .work/MarketTopic --check
python3 -B bench/project_methods.py
```

Lean with native computing checks the delivery of two images for four roles and the exact gas of the two end series with 112 and 313 child calls. For arbitrary series, Linked.lean terms apply on deployment, activation, locality of direct calls, coverage and key sharing. Comparison of methods reads the saved results of other compilers. It does not prove optimality on arbitrary loads.
