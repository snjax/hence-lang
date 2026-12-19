# Swap pricing

A pool holds 1,000,000 units of X and 5,000,000 units of Y. A trader deposits 123 X. Paying 615 Y would look reasonable at the initial price. It would also reduce the reserve product by 75,645. The largest safe payout is **614 Y**.

## Specify the reserve

[ProductBand.hence](../examples/auto/curves/ProductBand.hence) models the arithmetic of a fee-free swap. The method sets `k` to the product at entry and increases `x`. The compiler must choose `y` so the new product lies in the required interval.

```hence
contract ProductBand {
  state x, y, k: Nat
  const cap = 2^112 - 1
  constructor() { x = 1000000 y = 5000000 k = 5000000000000 }
  invariant 0 < x
  invariant 0 < y
  invariant x <= cap
  invariant y <= cap
  invariant k <= x * y
  invariant x * y < k + x

  external sell(amount: Nat) {
    require amount <= cap - x
    k = x * y
    x += amount
    y = ?
  }

  external view reserve() = y
}
```

The lower bound `k <= x * y` protects the pool. The upper bound `x * y < k + x` protects the trader. If the pool kept one extra unit of Y, the product would rise by another X reserve and exceed the bound. Since `x` is positive, exactly one integer Y reserve satisfies both.

## Check the trade

After `sell(123)`, the X reserve is 1,000,123. Compare three possible Y reserves.

| Y paid out | Remaining Y | New product | Result |
|---:|---:|---:|---|
| 615 | 4,999,385 | 4,999,999,924,355 | Below the lower bound |
| 614 | 4,999,386 | 5,000,000,924,478 | Both bounds hold |
| 613 | 4,999,387 | 5,000,001,924,601 | Above the upper bound |

## Prove the product cannot fall

```sh
src=examples/auto/curves/ProductBand.hence
out=.work/ProductBand
bin/hence build "$src" "$out" --engine auto
bin/hence verify "$src" "$out" --engine auto
bin/hence prove "$src" --nondecreasing 'x * y' --package "$out"
```

The first two commands check the implementation against the contract. The last checks an additional property of the transition and connects it to that package. The model only updates reserves. Actual swaps also need token settlement, minimum output, caller authorization where applicable and [callback safety](reentrancy-guide.md).

For the opposite trade direction, where the trader chooses the payout, see [Balancer V2](amm.md#balancer-v2).
