# Calculation of shares for the full range of uint256

In [Rates](Rates.hence), the formula `x * 997 / 1000` is defined, among other things, at `x = 2^256 - 1`. Multiplication in DSL is calculated over natural numbers. In EVM, the compiler can first get the quotient and the remainder. `d > 0` satisfies the following integer equality.

```
(x * k + b) / d = (x / d) * k + ((x % d) * k + b) / d
```

`b = 0` is sufficient for rounding down. At a fixed denominator, rounding up gives `b = d - 1`. If the numerator is placed in one word according to the input conditions, the compiler leaves a direct calculation. To decompose, it checks the `(d - 1) * k + b < 2^256` boundary as estimated from above. When even the remainder can cause overflow, this conversion does not apply. The arbitrary case of `uint256`’s three unlimited arguments is beyond its scope.

* In [Rates.gross](Rates.hence), the rate is greater than one. The result is greater than `M = 2^256 - 1` causes a revert with empty data. For positive constants `k` and `d`, the permissible limit is `((M + 1) * d - 1 - b) / k`.
* In [Policy](Policy.hence), the variable rate boundary of `k <= d` gives the invariant or the preceding `require`. Here, `d` and `b < d` are fixed.
* In [Fraction](Fraction.hence), both the bet and the denominator come through ABI. You need an explicit condition `units <= total` and an upper limit for making the balance on the bet. There's enough `total <= 2^128`, rounding down is applied. At zero denominator, the order of errors is maintained. For example, `proRata(x, 1, 0)` returns `InvalidFraction(1, 0)`, and `proRata(x, 0, 0)` reverts with empty data.
* In [Guarded](Guarded.hence), one price is involved in checking the minimum payout and falls into a successful answer or error argument. In [Weights](Weights.hence), each share is rounded separately. For `share`, the sum is always put in the word. For `rebate`, you need to check the sum after two divisions.

The package can be assembled and independently verified from the original file.

```sh
hence build examples/rates/Fraction.hence .work/Fraction --engine auto
hence verify examples/rates/Fraction.hence .work/Fraction --engine auto
```

A fixed set of tools is used for Anvil tests and comparisons with other compilers.

```sh
python3 bench/toolchain.py
python3 scripts/test_auto_muldiv.py --linked --gas
python3 bench/auto_muldiv.py
```

Tests check in Lean the original bytes DSL, ABI, placement and runtime. In negative control, the replacement of the remainder by the particular falls into both images and must be rejected by proof. Separately, Anvil correlates calls with integer calculations. The comparison uses [ProRata](../ProRata.hence) and [Wide](Wide.hence). For Wide, the [Solidity](../../bench/Wide.sol) and [Lithe](../../bench/Wide.lithe) versions share both multipliers before multiplying and check for overflow. The standard for all versions uses one division of Python over unlimited integers. Full input and configuration measurements are stored in `.work/auto-muldiv.json`.

On Anvil with the Cancun rules for Wide, the following values were obtained. In the right column for each input used the lowest price among the tested settings solc, Solar and Lithe. Deployment is measured throughout the transaction. For calls, the cost of execution is indicated.

| Measurement | auto | Best External Performance |
|---|---:|---:|
| Runtime size in bytes | 88 | 121 |
| Deployment | 72 249 | 79 570 |
| Success, 9 entry points | 229 | 238–276 |
| Overflow of the whole part | 117 | 160 |
| Addition overflow | 213 | 266 |
| Unknown selector | 51 | 53 |
| The ETH call | 51 | 20 |
| Trimmed data, length from 0 to 67 | 51 | 44–74 |

The cost of a call from ETH and the four shortest requests is higher than the best external option. In overflow checks, there are two adjacent inputs at `x = 10^18 + 1`, where an increase in the unit price turns the last allowable result into a failure.

## Binary betting scale

In [FixedPoint](FixedPoint.hence), one stands for `2^96` bet units. All `x` values from zero to `2^256 - 1` and `0 <= k < 2^96` rates are allowed. When decomposed into the partial and the remainder on the general `2^n` scale, where `48 <= n < 256`, the scheduler compares the usual DIV and MOD with the shift and mask of the lower bits. Restrictions remain on the size of the product of the remainder. For the mask, PUSH with a ready-made value and computation in EVM are considered. Of the variants with the same number of transitions, the planner rejects the increase in body size and the increase in the cost of execution before any transition or until the end of the body. By default, a smaller size is selected further, and when searching under the load, an option with a lower execution cost is also considered. With `k <= 2^96`, the divided divider literal is advantageous and the scheduler retains DIV and MOD.

Comparison of Anvil transactions for the same load on each option. Q96 strings use the source code, Q128 is reversed and the limit is written as `k <= 2^128 - 1`. Call columns include gas per calldata and the base transaction price.

| Scale and plan | Byte runtime | Creation | 8 Successful Calls | 3 rejections |
| --- | ---: | ---: | ---: | ---: |
| Q96 DIV and MOD | 70 | 68 239 | 174 184 | 65 403 |
| Q96 short mask | 60 | 66 217 | 174 176 | 65 394 |
| Q96 PUSH12 mask | 68 | 67 951 | 174 112 | 65 394 |
| Q128 DIV and MOD | 89 | 72 297 | 174 436 | 65 385 |
| Q128 PUSH16 mask | 74 | 69 247 | 174 388 | 65 385 |

The next test creates and checks each individual image, and to control it also changes the width of the mask by one bit and requires a failure to verify.

```sh
python3 scripts/test_auto_radix.py --linked --gas
```

## Two independent values of uint256

In [Wide](Wide.hence), both the quantity and the price can exceed the unit of the WAD scale. For the result of `x * y / d` and constant `2 <= d <= 2^128`, the compiler is able to separate both multipliers if one decomposition is not enough. Let's denote `q = x / d`, `r = x % d`, `p = y / d`, `s = y % d`. Then over the natural numbers.

```
x * y / d = q * y + (p * r + r * s / d)
```

First, it is checked that `q * y` fits into one word. The second check takes into account the sum in brackets equal to `r * y / d`. It does not exceed `y`, and the product of residues is less than `2^256`. For example, if `x = d + 1` and `y = 2^256 - 1`, the revert is only needed for the second check. With `x = d` and `y`, the answer is exact and equal to `y`. In both cases, the complete product takes more than one word.

For this decomposition, you need to check the limits of the result. The compiler uses them when returning through ABI, including writing the same value to state. An arbitrary intermediate expression, from which the result may decrease, requires a separate analysis. In the test, the scale, the order of the multipliers and the set of effects change. Checked and erroneous bytecode with replacement MOD to DIV.

```sh
python3 scripts/test_auto_limbs.py --linked --gas
```

In [Price](Price.hence), the divider is transmitted through ABI. The compiler extracts the `d <= 2^128` boundary from `require` and applies the same scheme, leaving both multipliers arbitrary `uint256`. If the boundary is exceeded, `Scale(d)` is called, even if the work would not fit in the word. For `d = 0`, division is not defined and the call reverts with empty data. At `d = 1`, the result matches the verified multiplication. If the unit is given by a literal, the compiler removes the division. For two arbitrary multipliers and a divisor without an upper bound, this scheme does not apply.

In [Invoice](Invoice.hence), both multipliers take up to 256 bits, and the correction sets the rounding in the formula `(x*y + b) / d`. Here, `d` and `b` should be constants, `2 ≤ d ≤ 2^128`, `0 ≤ b < d`. At `b = d - 1`, the result is rounded upwards, with `b = d / 2` to the nearest integer with the choice of the larger in the middle. For `x = q*d + r`, `y = p*d + s` compiler computes

```
q*y + (p*r + (r*s + b)/d)
```

The amendment is part of the younger part. The worst combination of `r*s + b ≤ (d-1)^2 + (d-1) = d*(d-1) < 2^256` residues. The expression in large brackets is equal to `(r*y + b)/d` with integer division and does not exceed `y`. Therefore, it is enough to check the `q*y` and the final addition. The test checks both forms of writing rounding up, changes the direction of rounding and the order of the multipliers, and on the 97 scale changes the correction in bytecode from 96 to 95 and requires Lean to fail.

```sh
python3 scripts/test_auto_rounding.py --linked --gas
```

## Quick search for discrepancies in rounding

Changing `wad - 1` to `wad - 2` in [Invoice](Invoice.hence) changes `due(1, 1)` from one to zero. Before the general proof, the examiner looks for such inputs near the boundaries of the integer division. For the input found, the Lean kernel reassembles the exact `.hence` bytes, calculates the method response, and executes the proposed runtime with the same ABI arguments. Confirmed discrepancy stops verification. Full proof is still required to issue the certificate.

Quick search is applied to pure expressions without state and invariants, with one to four single-word `UInt` arguments, one unsigned result and a final division by a constant from `256` through `2^256 - 1`. Diagnostic limits are 4096 bytes of the source, 2048 bytes of runtime and 4096 gas on a trial call. The test changes the correction and divider on scales WAD and Q128, checks for changes in the source and collects correct packages through `--engine auto`.

```sh
python3 scripts/test_auto_probe.py --linked
```
