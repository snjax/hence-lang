# Balancer and PancakeBunny

Two DeFi incidents illustrate how a locally correct calculation can measure the wrong quantity. In Balancer V2, an exact-output quote could understate a liability. In PancakeBunny, a receipt could include assets unrelated to the user's fee. The numbers below illustrate the accounting rules. They are independent of the historical transactions.

## Balancer V2

In an exact-input swap the pool chooses how much to pay out. Rounding that amount down can protect liquidity providers. In an **exact-output** swap the trader has already chosen the payout. The pool must price the entire obligation.

[Balancer's November 2025 postmortem](https://medium.com/balancer-protocol/nov-3-exploit-post-mortem-51dcbeb6b020) describes how the affected pools rounded down the scaled output before passing it to StableMath. Rounding the required payment up at the end could leave part of the payout unpriced. The [OpenZeppelin analysis](https://www.openzeppelin.com/news/understanding-the-balancer-v2-exploit) explains how low liquidity and changing ratios made the discrepancy significant.

### Where one unit goes

Take an 18-decimal token and a fixed conversion rate of 1.0375. Use integer units throughout. Let `U = 10^18`, initial balance `B = 1000 * U`, payout `q = U + 79` and normalized balance `N(x) = floor(x * 10375 / 10000)`.

| Quantity | Normalized units |
| --- | ---: |
| Exact value of the payout | 1,037,500,000,000,000,081.9625 |
| Standalone quote `N(q)` | 1,037,500,000,000,000,081 |
| Balance change `N(B) - N(B - q)` | 1,037,500,000,000,000,082 |
| Shortfall in the quote | 1 |

The same conversion function appears on both sides. Integer rounding breaks additivity. A test with `U + 80` instead would pass, since the extra 80 units convert to exactly 83. The chart and slider on the homepage subtract the common contribution of one token so you can see the last few units.

For any balance `B ≥ q` and nonnegative rate `r`, let `a = (B - q) * r` and `b = q * r`. The debit is `floor(a + b) - floor(a)`. Since the fractional part of `a` lies in `[0, 1)`, this debit is either `floor(b)` or `ceil(b)`. The smallest integer that always covers it is `ceil(b)`. A balance for which `B * r` is integral attains that upper bound.

### ExactOut in Hence

[ExactOut.hence](../examples/auto/curves/ExactOut.hence) isolates this conversion. The contract stores the result in `owed` so a test can read it through `normalized()`. The rate uses four decimal places, so `rate = 10375` represents 1.0375. The input cap of `2^112 - 1` bounds the intermediate product. It does not limit the 18-decimal token to four decimals.

```hence
external quote(rawOut: Nat, rate: Nat) {
  require rawOut <= cap
  require 0 < rate && rate <= cap
  let exact = rawOut * rate
  owed = ? {
    exact <= owed * scale &&
    owed * scale < exact + scale
  }
}
```

The first inequality rules out undercharging. The second rules out charging a whole extra unit, including when the conversion is exact. Together they select a unique integer. The compiler is free to implement that relation with a division and a bias.

Run the following from the repository root with the [quickstart tools](index.md). Choose an unused package path.

```sh
src=examples/auto/curves/ExactOut.hence
bin/hence build "$src" .work/ExactOut --engine auto
bin/hence verify "$src" .work/ExactOut --engine auto
python3 -B scripts/test_exact_out.py
```

The checked build has 107 creation bytes and 94 runtime bytes. The [regression test](../scripts/test_exact_out.py) replaces the bias 9,999 with zero before the division, rebuilds the matching deployment bytes, and asks Lean to check the same specification. The correct implementation passes. The modified one fails the arithmetic proof. Add `--gas` to the test to check 16 calls on a local [Anvil installation](../bench/README.md), including exact conversions, boundary values and reverts.

### What a pool certificate would need

The Lean certificate covers the conversion for the declared input domain. It does not cover the rate provider, StableMath, fees, settlement, or the full Balancer contracts. The balance argument above explains why this bound is useful.

For a pool, let `D` denote the independently specified StableSwap invariant computed on actual reserves using a single consistent rate snapshot. With rates, curve parameters and share supply fixed, require each successful swap to satisfy

```text
D(reserves after settlement) ≥ D(reserves before settlement)
```

If every swap satisfies that inequality and a revert restores the reserves, induction gives the same bound for every finite sequence. A verifier must relate raw token transfers to those reserves and account for intermediate observations during callbacks. Using the implementation's rounded inputs on both sides could hide the same error twice. Joins, exits and rate changes need separate rules. A lower bound on the invariant alone cannot guarantee every future user's execution price.

## PancakeBunny

A vault sends LP tokens to a router to redeem a performance fee. The router reports the assets recovered. Is that receipt sufficient evidence of the fee earned by the position?

In the [May 2021 incident](https://pancakebunny.medium.com/hello-bunny-fam-a7bf0c7a07ba), the reward calculation depended on the state of external pools. [Christoph Michel's analysis](https://cmichel.medium.com/bsc-pancakebunny-exploit-post-mortem-fc7466bda4f) describes both the LP balance already held by the pair and the influence of a live pool valuation. The pair could burn all LP tokens it held. The response could accurately describe the burn while attributing unrelated value to the current claim.

| History | Vault fee | LP already at the pair | LP burned | LP attributable to the position |
| --- | ---: | ---: | ---: | ---: |
| A | 2 | 0 | 2 | 2 |
| B | 2 | 30 | 32 | 2 |

Checking that the router succeeded, or even that a recipient's balance increased by exactly the reported amount, would accept both receipts. A proof that the AMM preserves its curve would also leave the reward calculation unconstrained.

### A rule for rewards

For a position and accounting period, define `earned` from independently attributable fees and an approved valuation. Let `paid` include all previous claims against that entitlement. One possible policy for a full claim is

```text
paid ≤ earned
minted = earned - paid
paid after the claim = paid + minted
```

Now compare any two successful claims with the same entitlement, attributable fees, prior payments and independent valuation. Let unrelated LP balances and temporary spot prices differ. The two claims must mint the same amount. Also check rejected claims for rollback and prove that a legitimate claim can complete. Otherwise a contract that always reverts could pass the comparison.

This is a proposed protocol property. Proving it requires independent definitions of income and valuation, verified accounting across all issuance paths, and explicit [assumptions about external contracts](language.md#external-calls-and-trust). The alpha includes no certificate for PancakeBunny. See [coverage](status.md) and [trust assumptions](trust.md).
