# AMM invariants

This example uses a constant product pool. For Balancer V2 and the StableMath input conversion, see [exact-output swaps](amm.md#balancer-v2).

A pool holds 100 X and 150 Y against 100 LP shares. Alice brings 1 X and wants one new share. How much Y should she contribute? Specify the value each share must retain and the largest acceptable rounding error. Hence computes the new reserve.

## Minting shares

For a constant product pool, write **k = x · y** for the reserve product and **L = √k** for liquidity. A holder of one share has a fraction **1/s** of the pool. Preserving **L/s** protects that share against dilution. With positive reserves and supply we can compare its square **V = (L/s)²** exactly, without computing a square root. Doubling both reserves and the share count leaves V unchanged.

Alice's deposit takes both X and the share count to 101. To keep V at least 1.5, the pool needs at least 151.5 Y. Reserves are integers in the token's smallest unit.

| Alice adds | Final Y | Final xy | Final V | Result |
|---:|---:|---:|---:|---|
| 1 Y | 151 | 15,251 | 151/101 ≈ 1.495 | Dilutes existing shares |
| **2 Y** | **152** | **15,352** | **152/101 ≈ 1.505** | **Within both bounds** |
| 3 Y | 153 | 15,453 | 153/101 ≈ 1.515 | Overcharges Alice |

[Join.hence](../examples/auto/curves/Join.hence) models the reserve update for a fee-free deposit. The caller specifies the X contribution `dx` and the number of shares `m` to mint. The pool determines the required Y reserve.

```hence
invariant nondecreasing(x * y / s^2)

external mint(dx: UInt, m: UInt)
  where dx * s <= x * m && dx <= cap - x && m <= cap - s
{
  x += dx
  s += m
  y = min ?
}
```

## Read the invariant

`nondecreasing` compares the exact ratio at the end of each successful mint with its value at the start of **that call**. After Alice’s deposit the next mint must preserve at least 152/101, even though the pool started at 150/100. Truncating both ratios to integers would hide the loss.

`y = min ?` selects the smallest final reserve that protects the LPs. For a new supply `t = s + m`, the exact reserve that preserves V is

**Y\* = x · y · t² / ((x + dx) · s²)**

The lower bound and minimum together select the unique integer Y satisfying **Y\* ≤ Y < Y\* + 1**. At 151.5 only 152 fits. At 304 only 304 fits. The compiler emits arithmetic for that integer. There is no on-chain search or extra storage slot for the previous ratio.

Lean expands the declaration into two integer comparisons. Set `target = x · y · t²` and `unit = (x + dx) · s²`. Each successful mint must satisfy

- `target ≤ Y · unit` to protect existing LPs.
- `Y · unit < target + unit` to limit Alice’s charge.

The domain condition `dx * s <= x * m` limits X to its proportional contribution so the pool never has to pay out Y. The [full contract](../examples/auto/curves/Join.hence) requires positive reserves and supply, and caps each field at `2^60 - 1`. That leaves room for four factors and the rounding adjustment in a 256-bit word. The conditions `dx <= cap - x` and `m <= cap - s` keep the caps on X and supply. Without them the build fails and shows a call that breaks a cap, because these invariants say nothing about Y. The invariant `y <= cap` does, so it generates a feasibility check. If `target > cap · unit`, no Y fits and the call reverts.

## Verify the bytecode

```sh
src=examples/auto/curves/Join.hence
out=.work/Join
hence build "$src" "$out" --engine auto
hence verify "$src" "$out" --engine auto
```

The build and verify commands generate and check a certificate for the runtime and its deployment. The [regression test](../scripts/test_join.py) changes the rounding arithmetic in the bytecode and checks that Lean rejects both variants against the same specification. From a source checkout, `python3 scripts/test_join.py --gas` also deploys all three versions on Anvil and reads the resulting reserves and share counts.

| Implementation | First mint, 1 X for 1 share | Next proportional mint, 101 X for 101 shares |
|---|---|---|
| Verified | 152 Y | 304 Y |
| Round down | 151 Y violates the lower bound | — |
| Always add one after division | 152 Y | 305 Y violates the strict upper bound |

Both columns show total Y reserves. The second mint doubles X and the share count, so Y should double exactly. Changing a single byte in the rounding adjustment from `unit − 1` to `unit − 0` passes the first example and overcharges on the second.

The example covers accounting only. A live pool must collect the deposits, credit the right LP, enforce the caller's limits and handle [callbacks](reentrancy-guide.md).

## Choosing the value function

The lower bound applies across any sequence of these mints because each step compares V with its value at entry. The one-unit error bound applies separately to each mint. Rounding gains can accumulate. V measures liquidity per share in this model. It gives no guarantee about market prices or either token's individual balance after a swap.

Choose the metric for the pool. If an invariant D scales linearly when all reserves scale together, use `D / s`. For constant product, `D = √(xy)`. Squaring that nonnegative ratio gives `xy / s²` and avoids computing a square root. Another curve needs its own D and a bound on the effect of one unit of the chosen reserve.

For a separate pool model with swaps, mints and burns, see [FullLiquidity.hence](../examples/pools/projects/FullLiquidity.hence). The Lean theorem [Epoch.preserves](../Hence/DSL/Examples/LiquidityHistory.lean) proves non-dilution during an uninterrupted period of positive share supply.

## Swaps at fixed supply

When the number of shares stays constant, protecting V reduces to protecting `xy`.

A pool holds 1,000,000 units of X and 5,000,000 units of Y. A trader deposits 123 X. Paying 615 Y would look reasonable at the initial price. It would also reduce the reserve product by 75,645. The largest safe payout is **614 Y**.

[ProductBand.hence](../examples/auto/curves/ProductBand.hence) models the arithmetic of a fee-free swap. The method sets `k` to the product at entry and increases `x`. The compiler must choose `y` so the new product lies in the required interval.

```hence
contract ProductBand {
  state x, y, k: UInt
  const cap = 2^112 - 1
  constructor() { x = 1000000 y = 5000000 k = 5000000000000 }
  invariant 0 < x
  invariant 0 < y
  invariant x <= cap
  invariant y <= cap
  invariant k <= x * y
  invariant x * y < k + x

  external sell(amount: UInt) {
    require amount <= cap - x
    k = x * y
    x += amount
    y = ?
  }

  external view reserve() = y
}
```

The lower bound `k <= x * y` protects the pool. The upper bound `x * y < k + x` protects the trader. If the pool kept one extra unit of Y, the product would rise by another X reserve and exceed the bound. Since `x` is positive, exactly one integer Y reserve satisfies both.

### Check the trade

After `sell(123)`, the X reserve is 1,000,123. Compare three possible Y reserves.

| Y paid out | Remaining Y | New product | Result |
|---:|---:|---:|---|
| 615 | 4,999,385 | 4,999,999,924,355 | Below the lower bound |
| 614 | 4,999,386 | 5,000,000,924,478 | Both bounds hold |
| 613 | 4,999,387 | 5,000,001,924,601 | Above the upper bound |

### Prove the product cannot fall

```sh
src=examples/auto/curves/ProductBand.hence
out=.work/ProductBand
hence build "$src" "$out" --engine auto
hence verify "$src" "$out" --engine auto
hence prove "$src" --nondecreasing 'x * y' --package "$out" --engine alpha
```

The first two commands check the implementation against the contract. The last checks an additional property of the transition and connects it to that package. The model only updates reserves. Actual swaps also need token settlement, minimum output, caller authorization where applicable and [callback safety](reentrancy-guide.md).

Can a trader profit by cycling through three assets? The [no-arbitrage example](no-arbitrage.md) proves a rule about entire trading histories in a Stable pool. For trades where the trader chooses the payout, see [Balancer V2](amm.md#balancer-v2).
