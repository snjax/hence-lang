# Choosing a DeFi example for the Hence landing page

The selection favors a real incident where a plausible line of Solidity loses money, a reader can check the result mentally and a short invariant determines the correct integer answer. The incidents below are grouped by arithmetic, without ranking by loss size.

## Eleven incidents

| Incident and source | Arithmetic issue | Fit for the first screen |
| --- | --- | --- |
| [Hundred Finance, 2023](https://medium.com/hundred-finance/15-04-23-hundred-finance-hack-post-mortem-d895b618cf33) | A withdrawal burned too few share units when a donation had made each unit very valuable. | **Chosen.** One division, two possible answers, one visible shortfall. |
| [Sonne Finance, 2024](https://medium.com/%40SonneFinance/post-mortem-sonne-finance-exploit-12f3daa82b06) | The same precision problem recurred in a nearly empty lending market. | Strong evidence of recurrence. Market initialization adds a second story. |
| [HopeLend, 2023](https://www.certik.com/blog/hopelend-incident-analysis) | The liquidity index magnified rounding in the conversion to scaled balances. | Readers need the index and its units first. |
| [zkLend, 2025](https://www.halborn.com/blog/post/explained-the-zklend-hack-february-2025) | Division by an inflated accumulator rounded down the balance debit. | Clear arithmetic but a Solidity example would be a translation from Cairo. |
| [Bunni, 2025](https://www.theblock.co/news/regulation/2025-09-04-bunni-smart-contract-rounding-error-369564) | Rounding idle balances during withdrawals distorted the liquidity accounting. | Requires explaining idle and deployed assets together. |
| [Balancer V2, 2025](https://www.certora.com/blog/breaking-down-the-balancer-hack) | Scaling a requested output down understated its cost in the pool's internal units. | Good [second example](../docs/amm.md#balancer-v2) once the rate and units are clear. |
| [KyberSwap Elastic, 2023](https://blog.kyberswap.com/post-mortem-kyberswap-elastic-exploit/) | Rounded price movement and the decision to cross a tick could disagree. | Needs a price diagram and two related state transitions. |
| [Resupply, 2025](https://www.halborn.com/blog/post/explained-the-resupply-hack-june-2025) | An exchange rate rounded to zero and undermined the debt limit. | Needs a definition of the direction of the price quote. |
| [Abracadabra, 2024](https://www.theblock.co/news/ecosystems/2024-01-30-abracadabra-finance-drained-of-estimated-6-4-million-in-apparent-security-attack-275072) | Loss of precision undermined the solvency check. | A useful follow-up on debt accounting across calls. |
| [Cetus, 2025](https://crypto.news/cetus-hack-post-mortem-reveals-overflow-bug-behind-223m-exploit/) | A shift could lose high bits despite an overflow check. | The word size and Move implementation would dominate the example. |
| [Uranium Finance, 2021](https://immunefi.com/blog/bug-fix-reviews/hack-analysis-uranium-finance-april-2021/) | The two sides of a pool invariant used inconsistent scale factors. | A memorable mismatch, but easy to dismiss as a typo. |

The [withdrawal example](../docs/incidents.md#hundred-finance) uses illustrative totals. A share unit covers 500 of the 999 assets withdrawn. The first rule requires coverage. The second prevents overcharging a user who withdraws exactly 500. Solidity can implement both correctly with upward rounding. The example shows how to specify the economic requirement directly.

The demonstration covers a quote given the totals. It leaves the source of those totals, the actual burn, transfers and lending checks to the surrounding protocol. The Solidity line simplifies the calculation and assumes the product fits in one word.

## Design references

[Lithe](https://lithe-lang.org/) and [Verity](https://veritylang.com/) show how quickly a new language can lead into code and documentation. [Certora](https://www.certora.com/) pairs verification with a distinctive illustration. [Bun](https://bun.com/) gets concrete evidence close to its main action. [Gleam](https://gleam.run/) and [Typst](https://typst.app/) made useful comparisons for illustration and whitespace. [Rust](https://rust-lang.org/) and [Oxc](https://oxc.rs/) provided contrasting examples of color and density.

## Screenshot reviews

Each round used three fresh AI reviewers with no project conversation. They saw Chromium screenshots in varying orders without being told which site belonged to the requester. Product names remained visible. Desktop comparisons used 1440 × 940. Mobile views at 390 × 844 helped judge the variants. The votes describe a small design review. They give no measure of visitor conversion or statistical significance.

| Round | Comparison | Result and decision |
| --- | --- | --- |
| 1 | Blue hero with a trefoil vs white hero | 2–1 for blue. Reduce the space taken by the illustration on phones. |
| 2 | Light and dark code cards with explicit results vs matching dark cards | 2–1 for contrasting cards. Keep each explanation with its code on phones and label what one share covers. |
| 3 | Full methods vs Bun, Lithe and Certora | All three ranked Bun first and Hence second. The method headers pushed the key lines below the fold. |
| 4 | Compact hero and excerpts vs an annotation over the illustration | 2–1 for compact. Show just the arithmetic and both rules, then link the complete method. |
| 5 | Revised excerpts vs the same three reference screenshots | Two ranked Hence first and one ranked Bun first. All three put Hence ahead of Lithe and Certora. Enlarge the chart labels and check narrow widths. |

After these reviews the hero illustration changed to a [withdrawal chart](withdrawal.svg). The examples now stay side by side on phones. The [browser check](check-layout.cjs) checks their order, row alignment, arithmetic line breaks and chart labels. The [proof command](../docs/incidents.md#verify-the-quote) tests the implementation separately.
