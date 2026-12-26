# Balancer and PancakeBunny

In both incidents the contract calculated correctly, but the wrong thing. The numbers below are small examples and not the historical transactions.

## Balancer V2

A trader can choose how much the pool **pays out**, and the pool calculates the price. In the affected pools the payout was first multiplied by a rate, and this product was rounded down. So the pool could charge for less than it paid. [Balancer's report](https://medium.com/balancer-protocol/nov-3-exploit-post-mortem-51dcbeb6b020) describes the mistake, and the [analysis of OpenZeppelin](https://www.openzeppelin.com/news/understanding-the-balancer-v2-exploit) explains how low liquidity made the small difference large. In the [code](https://github.com/balancer/balancer-v2-monorepo/blob/master/pkg/pool-utils/contracts/BaseGeneralPool.sol) it is the call of `_upscale` in `_swapGivenOut`.

Take a rate of 1.0375 and a pool with 800 units that pays out 40:

| Amount times rate | Exact | Rounded down |
| --- | ---: | ---: |
| Balance before, 800 | 830 | 830 |
| Balance after, 760 | 788.5 | 788 |
| Payout, 40 | 41.5 | 41 |

The balance falls by 830 − 788 = **42**, but the trader pays for **41**. With a payout of 80 both numbers are 83, so a test with that amount does not find the mistake.

The balance falls by the exact product, rounded either down or up. It depends on the balance which of the two it is. So only the product rounded **up** is always enough.

### The same step in Hence

[ExactOut.hence](../examples/core/ExactOut.hence) asks for the least number that covers the payout. The rate has 18 decimals, so 1.0375 is `1037500000000000000`.

```hence from=examples/core/ExactOut.hence
contract ExactOut {
  const WAD = 10^18

  external view quote(amountOut: UInt, rate: UInt) {
    let scaledOut = min ? { scaledOut * WAD >= amountOut * rate }
    return scaledOut
  }
}
```

For 40 units the answer is 42, and for 80 it is 83. The product of the two arguments can be larger than 2^256, and the compiler calculates with it exactly. Only the result has to fit into 256 bits, and the report names this reason to revert.

Try it, after [installing the command and the examples](index.md#install-hence):

<!-- sh: hence examples -->
```sh
src=examples/core/ExactOut.hence
hence build "$src" .work/ExactOut
hence verify "$src" .work/ExactOut
```

Code that rounds down returns 41 for the first payout, and gets no certificate for this source.

The certificate covers this step only, and not the rate, the fees or the formula of the pool. For a whole pool, state what must never fall, as the [pool among the patterns](patterns/pools.md) does. Its rule is about the reserves themselves. If a rule used the rounded numbers of the code, it would repeat the mistake.

## PancakeBunny

A vault sent LP tokens to a pair to redeem a fee, and minted rewards for what came back. The pair burns **all** LP tokens that it holds, also those that were there before. So the answer was true, but a part of it had nothing to do with the fee:

| Case | Fee of the vault | LP tokens already at the pair | LP tokens burned |
| --- | ---: | ---: | ---: |
| A | 2 | 0 | 2 |
| B | 2 | 30 | 32 |

The rewards also depended on the price in a pool at that moment. See the [report of the project](https://pancakebunny.medium.com/hello-bunny-fam-a7bf0c7a07ba) and the [analysis of Christoph Michel](https://cmichel.medium.com/bsc-pancakebunny-exploit-post-mortem-fc7466bda4f).

It would not have helped to check that the call succeeded, or that the balance grew by exactly the amount in the answer. Both are true in case B.

**What to write down instead:** the contract records what each position has earned, from its own numbers, and mints at most that. What a call returns can limit the reward, but never raise it. The [staking contract](patterns/vaults.md#rewards-for-stakers) counts rewards in this way, from the stakes that it knows.

There is no certificate for PancakeBunny or a copy of it. For incidents with a small contract that you can run, see [Euler, Hundred Finance, Beanstalk and Opyn](incidents.md).
