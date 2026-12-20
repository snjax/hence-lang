# Balancer and PancakeBunny

Two DeFi incidents illustrate how a locally correct calculation can measure the wrong quantity. In Balancer V2, an exact-output quote could understate a liability. In PancakeBunny, a receipt could include assets unrelated to the user's fee. The numbers below illustrate the accounting rules. They are independent of the historical transactions.

## Balancer V2

In an exact-input swap the pool chooses how much to pay out. Rounding that amount down can protect liquidity providers. In an **exact-output** swap the trader has already chosen the payout. The pool must price the entire obligation.

[Balancer's November 2025 postmortem](https://medium.com/balancer-protocol/nov-3-exploit-post-mortem-51dcbeb6b020) describes how the affected pools rounded down the scaled output before passing it to StableMath. Rounding the required payment up at the end could leave part of the payout unpriced. The [OpenZeppelin analysis](https://www.openzeppelin.com/news/understanding-the-balancer-v2-exploit) explains how low liquidity and changing ratios made the discrepancy significant.

In the [V2 swap code](https://github.com/balancer/balancer-v2-monorepo/blob/master/pkg/pool-utils/contracts/BaseGeneralPool.sol), `_swapGivenOut` calls `_upscale` before `_onSwapGivenOut` and `_downscaleUp` afterwards. The [scaling helper](https://github.com/balancer/balancer-v2-monorepo/blob/master/pkg/solidity-utils/contracts/helpers/ScalingHelpers.sol) uses `mulDown`. The landing page condenses those calls and omits fees. Its example isolates the loss of precision in that first conversion.

### Where one unit goes

Consider an 18-decimal token with a fixed rate **r = 1.0375**. Let **B** be the token balance and **q** the requested output, both in the smallest raw units. Write **N(B) = ⌊B · r⌋** for the integer balance used for pricing. The pool has 800 units and pays out 40.

| Calculation | Exact | Rounded down |
| --- | ---: | ---: |
| Balance before, N(800) | 830 | 830 |
| Balance after, N(760) | 788.5 | 788 |
| Payout alone, N(40) | 41.5 | 41 |

The normalized balance falls by **830 − 788 = 42**. Pricing only 41 units leaves a gap. Try a payout of 80 instead. The scaled payout is exactly 83 and the two calculations agree. The example uses small numbers to expose the discrepancy. Adding a full token to the payout preserves the same fractional remainder at this rate.

For any balance `B ≥ q` and nonnegative rate `r`, let `a = (B - q) * r` and `b = q * r`. The debit is `floor(a + b) - floor(a)`. Since the fractional part of `a` lies in `[0, 1)`, this debit is either `floor(b)` or `ceil(b)`. The smallest integer that always covers it is `ceil(b)`. A balance for which `B * r` is integral attains that upper bound.

### ExactOut in Hence

[ExactOut.hence](../examples/auto/curves/ExactOut.hence) specifies the least normalized output that covers the requested raw transfer. `WAD = 10^18` is the fixed-point unit. The rate 1.0375 is represented by `1037500000000000000`. The harness stores the result so the test can read it through `normalized()`.

```hence
external quote(amountOut: UInt@uint256, rate: UInt@uint256)
  where rate > 0
{
  invariant scaledOut * WAD >= amountOut * rate
  minimize scaledOut
}
```

The only entry condition is a positive rate. Both inputs may use all 256 bits. The `invariant` sets a lower bound without discarding a fraction. The `minimize` objective sets a strict upper bound. Write **T = amountOut × rate** and **z = scaledOut**. Lean checks both inequalities on every successful call.

**T ≤ z · WAD < T + WAD**

Equivalently, **z = ⌈T / WAD⌉**. The maximum excess is strictly less than one normalized unit. For 40 units out, the interval is **41.5 ≤ z < 42.5**. For 80 it is **83 ≤ z < 84**. In both cases exactly one integer fits.

Run the following from the repository root with the [quickstart tools](index.md). Choose an unused package path.

```sh
src=examples/auto/curves/ExactOut.hence
bin/hence build "$src" .work/ExactOut --engine auto
bin/hence verify "$src" .work/ExactOut --engine auto
python3 -B scripts/test_exact_out.py
```

The full-range build has 239 creation bytes and 226 runtime bytes. The compiler computes the product across two words. The rounded result can also exceed one word. Both storage slots belong to `scaledOut`. A successful quote always stores the entire result. The one-word getter `normalized()` reverts if the high word is nonzero.

Run `python3 scripts/test_exact_out.py --gas` to check boundary values, reads and reverts on [Anvil](../bench/README.md). The [test](../scripts/test_exact_out.py) also uses a narrower fixture to isolate two changes to the rounding adjustment in a single-word implementation.

| Adjustment before division | 40 out | 80 out | Certificate |
| --- | ---: | ---: | --- |
| WAD − 1 | 42 | 83 | Accepted |
| 0 | 41 | 83 | Rejected for underpricing |
| WAD | 42 | 84 | Rejected for overpricing |

### What a pool certificate would need

The Lean certificate covers the conversion for the declared input domain. It does not cover the rate provider, StableMath, fees, settlement, or the full Balancer contracts. The balance argument above explains why this bound is useful.

For a [Balancer stable pool](https://docs.balancer.fi/concepts/explore-available-balancer-pools/stable-pool/stable-math.html), let `D` denote the independently specified StableSwap invariant computed on actual reserves using a single consistent rate snapshot. With rates, curve parameters and share supply fixed, require each successful swap to satisfy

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

This is a proposed protocol property. Proving it requires independent definitions of income and valuation, verified accounting across all issuance paths, and explicit [assumptions about external contracts](fixed.md#external-calls-and-trust). The alpha includes no certificate for PancakeBunny. See [proof coverage](verification.md).

For runnable examples, compare [Euler, Hundred Finance, Beanstalk and Opyn](incidents.md). Each case includes a small contract and a faulty version that violates its specification.
