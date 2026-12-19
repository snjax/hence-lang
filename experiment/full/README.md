# Curve 3pool accuracy and exchange check

[Spec.lean](Spec.lean) specifies the exchange result of Curve. The [Creation code](curve.creation.hex) and [runtime](curve.runtime.hex) are assembled with additional verification. Successful verification ensures accuracy for both virtual points. A separate [searcher](search.runtime.hex) shows how it is guaranteed to get valid points on EVM in the area below. **End-to-end proof of all Curve and Uniswap V1 methods has not yet been obtained.** The boundaries of proof are listed below.

## What exactly are we approaching?

Take the actual amount of input token. We bring all reserves to 18 decimal places. For each of the six pairs, we fix the input coordinate `x` and the remaining reserve `z`. In the output coordinate, we look for the non-negative real root `r` with the overall positive whole `D`. For `a = 3A`, the equation and tolerance are

```text
27 x r z · (a · (x + r + z) + D − a · D) = D⁴
|y − r| ≤ 4 + |r| / 10¹⁸
```

The requirement is valid twice. We'll take the original `x, y, z` first. Then enlarge `x` by normalized input and replace `y` with virtual `v` remainder, keeping `D` and `z`. From `gross + v + 1 = y` we get the amount before the fee. The unit of rounding shall be counted separately. The actual reserve after the fee and the virtual point are different. Payment and share equations are imported from [Curve3Pool.lean](../Curve3Pool.lean).

One normalized unit is equal to 10⁻¹⁸ token. With `r = 10²⁴`, that is, a million tokens, the tolerance is 1 000 004 of such units or 0.000000000001000004 of the token. USDC and USDT have the lowest payout equal to 10⁻⁶ tokens. For the DAI, it's 10⁻¹⁸. The tolerance refers to the reserve coordinate, so the relative error of a very small payout may be greater than 10⁻¹⁸.

[Theorems fillEstimate and quoteEstimate](Error.lean) relates the payout and quote to the roots before and after the exchange. For this, the conditions of DSL and the permissible fee are sufficient. For an iterative algorithm, there is also [separate proof of twoRoots](Payout.lean). If `u` is equal to the number of normalized units in the minimum unit of the output token, then the payment is executed.

```text
|paid · u − (1 − fee / 10¹⁰) · (r − s)| ≤ u + 9 + (r + s) / 10¹⁸
```

Here `u = 1` for DAI and `10¹²` for USDC and USDT. Nine units are composed of two absolute tolerances and a rounding unit. The same boundary applies to the quotation, although the order of rounding the fee is different. `returnedEstimate` applies it to a successful return under `totalQuote`'s premises. In [Settlement.lean](Settlement.lean), `paid ≤ quote ≤ paid + 1` is separately proven for a single settlement in the minimum units of the output token.

The boundary can be calculated before the exchange, knowing the original output reserve `y`. In [Budget.lean](Budget.lean) for the same `D` and `v` proved the evaluation of `u + 9 + (2y + 7)/(10¹⁸ − 1)`. For a reserve of up to a million tokens, the payout error and quote relative to the ideal amount after the fee is less than `u + 2 000 010` normalized units. This is less than 0.000000000002000011 DAI or 0.000001000002000010 USDC. The evaluation compares the roots with one accepted `D`. It does not imply equivalence to another `D` selection algorithm.

## How Testing Works in EVM

[Builder.](build.py) changes the output of `get_y` to PC 7190. For `get_dy`, `get_dy_underlying`, and `exchange`, one common block is executed along the way. It calculates `R = 4 + floor(y / 2⁶⁰)` for each coordinate being checked and checks the polynomial signs at the ends of the segment from `max(0, y − R)` to `y + R`. No material roots or fractional arithmetic are needed in EVM.

- [Precision.lean](Precision.lean) proves that passing the test entails the existence of a root in the required tolerance. In [Acceptance.lean](Acceptance.lean), a sufficient pass condition is proved for both points if `|y − r| ≤ 3 + r / (2 · 10¹⁸)` and the range limits are met. Between the two assessments, there may be failures.
- [Wide.lean](Wide.lean), [Guard.lean](Guard.lean), and [Bounds.lean](Bounds.lean) check the comparison of 512-bit works with `MULMOD`. It requires `0 < D < 2¹⁰⁸`, `3A < 2²⁴` and all validated normalized coordinates, including increased input reserve and `v`, less than 2¹⁰⁸. That’s about 324,5 trillion tokens. The block rejects values outside the range. The previous arithmetic of the initial pool may be completed earlier.
- [Program.lean](Program.lean), [Bytes.lean](Bytes.lean), and [Artifact.lean](Artifact.lean) associate these statements with bytes. `executed` for any memory and stack proves the result of 454 bytes of verification. `linked` verifies the full runtime, decoding, fault address, and creation code portion. In [CurveProtocol.lean](CurveProtocol.lean), `anySolver`’s theorem does not require proof of the accuracy of `D` and `v`.
- [Return.lean](Return.lean), [Quote.lean](Quote.lean), [Link.lean](Link.lean), and [Path.lean](Path.lean) link the output of the cycle to the return of the quote. The `totalQuote` theorem covers arbitrary `D, v` and all different `i, j`s from PC 7190 at `QuoteFrame`, stored stack and allowable fee. If `v + 1 ≤ y` passes the test, the answer will satisfy `quote`. Otherwise proven revert.
- [Settlement.lean](Settlement.lean) proves `fill`, that the number of shares is fixed, and that the failure state is maintained for the sequences of mathematical exchange and reading operations, and the success of the external payment is determined by the Boolean input.

## How the tolerance was calibrated

[Observations Anvil](quote.json) obtained [post-deployment and the usual first installment](observe.py) at `A = 2000`. The numbers in the table are rounded up to a millionth of a normalized unit. Errors are calculated with an integer square root and check signs at the ends of the interval. In JSON, the fields `errorMicroUnits` and `maxErrorMicroUnits` store these values multiplied by 10⁶.

| Reserves in whole tokens DAI, USDC, USDT | Entry USDC → DAI | Do. | After | Outcome |
|---|---:|---:|---:|---|
| 1 000 000, 1 000 000, 1 000 000 | 9 190 | 0 | 1,000005 | Coincided with the original. |
| 1 000 467, 1 000 000, 1 000 000 | 11 994 | 0,885060 | 1,000076 | Coincided with the original. |
| 1 000 000, 100 000, 1 | 10 000 | 8,957713 | 0,926589 | Coincided with the original. |
| 1, 100 000, 0,000001 | 10 000 | 0,088466 | 7,269345 | revert in the new version |

In [Relative.lean](Relative.lean), for the third line, Lean proved an error between 8 and 9 for the actually calculated `D`. One absolute tolerance of 4 is not enough. In [Reject.lean](Reject.lean), it is proved that in the last row, when `D` is calculated, the endpoint is out of tolerance, although the values are included in the bit value. The previous build returns the `173633081791397513`, the new one rejects the quote. Revert `exchange` and the observable state are confirmed on Anvil. It's **change**. The conclusion that there are no other suitable `D` from this example does not follow.

[Examples.lean](Examples.lean) associates the result from PC 0 in the first two cases with `price` and `quote`. Another 186 quotes on five reserve configurations in six directions coincided with the calculation of integers of arbitrary length. The maximum coordinate error in this individual sample did not exceed 0.974338. In Lean, `allPairs` checks a separate grid of 72 examples. These samples do not provide a universal guarantee of convergence.

## Achievability of tolerance on EVM

There is also constructive proof. [Second algorithm](Search.lean) divides the integer interval twice. For 108 steps, he selects `D` between 0 and 2¹⁰⁸, then for 108 steps he finds the virtual remainder of `v` between 0 and `y`. For the second point, the root is between `v` and `v+1`. For the first, you need to take into account the rounding of `D`. The multiplier 4 in sufficient condition `4y ≤ R(y) · (D+1)` arises when estimating the difference of the fourth powers of neighboring numbers. This explains the choice of `R(y) = 4 + floor(y / 2⁶⁰)`. Optimality of constants has not been proven.

In [Reachable.lean](Reachable.lean), theorems `oneToken` and `complete` guarantee suitable `D` and `v` for all inputs of the next class.

- Input and third reserves contain at least one whole token. A positive balance is enough for the weekend. In normalized units, each of the three reserves is strictly less than 2¹⁰⁸/3, that is, about 108 trillion tokens.
- The input reserve does not decrease after intake and remains strictly below 2¹⁰⁸. The gain satisfies `0 < 3A < 2²⁴`.

This is a sufficient condition for proof. The pool itself doesn't have that minimum. Theorem `reserveProduct` weakens the requirement for two reserves to `min(y, 4·2⁶⁰)² ≤ 27xz`. A more general area of `Domain` allows for other reserves if there is a suitable lower bound of `b` for `D`. For example, 1 DAI, 100 000 USDC, and 0.000001 USDT [extremeorem](Solution.lean) prove this at `b = 10¹⁸`. The choice of `D = 200521962036052966565` gives the quotation of `173633081791397506`, 7 minimum units of DAI less than the historical one. The clearance remains the same.

[366 byte module](search.runtime.hex) takes the five words `3A, x, y, z, x + dx` and returns the two words `D, v`. The coordinate order is [binding](Solution.lean). [SearchVM.lean](SearchVM.lean) and [SearchLoop.lean](SearchLoop.lean) check transitions, calculations and both loops bytes. [SearchEntry.lean](SearchEntry.lean) and [SearchProof.lean](SearchProof.lean) associate them with PC 0 and return. `badABI` proves revert when the wrong length is attached to ETH and the word is out of bit. `fromPC0` proves that the 22 657 steps of the model are a valid pair when `Domain` is executed. The module itself checks the format and bit. For inputs outside `Domain` with the correct format, there is no guarantee of accuracy.

In [Solution.lean](Solution.lean), `solves` and `realizable` associate the returned pair with `price`, `quote` and the existence of an acceptable state `fill` when the minimum payout is reached. The module itself only calculates the numbers. On [eight Anvil calls](search.json), the calculations cost 73 923–74 697 gas without the base transaction cost and calldata. It's a stand-alone experiment. It does not add gas to the table below and is not called automatically when the main assembly fails. Therefore, in an extreme example, the main assembly still reverts.

### Comparison with the exact curve

For binary search, you can eliminate the error at the very point of reference. In [Ideal.lean](Ideal.lean), theorem `idealFromBytes` takes the actual input words and the `d, v` pair returned bytecode. There are real `D` and `s`, for which **reserve** and reserves after exchange lie exactly on the same surface until the fee is deducted. Proved.

```text
d ≤ D ≤ d + 1
F(x, y, z) = F(x + dx, s, z) = D
v ≤ s ≤ min(y, v + 1 + R(y))
|amount · u − (1 − fee / 10¹⁰) · (y − s)| ≤ u + R(y)
```

`F` is defined by the 3pool equation at the beginning of the document. Theorem `uniqueIdeal` proves the uniqueness of positive `D` and non-negative `s` for these reserves. The valuation is valid for quotation and payment when applying the corresponding formulas to `y − v − 1`. With a reserve of up to a million tokens, `millionExact` gives `R(y) ≤ 867 365`. The error is 0.000000000000867366 DAI or 0.000001000000867365 USDC. This more stringent assessment depends on how `d` and `v` are selected in a separate module. For the basic assembly with the Newton method, the above conditional estimate applies for one accepted whole `D`.

In [eight-dimensional](search.json), the payout formula for 18 characters and the fee of 0.04% were separately applied to the returned numbers. For comparison, [script](search.py) encloses real roots in grid intervals in increments of 2⁻¹⁹² of the normalized unit. The top error score, rounded up to a millionth of a unit, is recorded in `idealErrorMicroUnits`. In all eight cases, it did not exceed 2,842409 normalized units, including 0,157430 in the example with the failure of the main assembly. These are observations at selected entry points.

## Coverage and limitations

For [3pool constructor](Constructor.lean), the [installed](Init.lean) theorem links running from PC 0 to validating arguments, storing and returning all 19 641 bytes of a new runtime or revert. The initial vault is empty, the arguments are set with eight ABI words. For `CODECOPY`, a special semantics is used to copy these words and return a slice of the creation code. Constructor checks repeat the original contract and do not in themselves guarantee the admissibility of fee and amplification.

**Curve.** [Dispatch.lean](Dispatch.lean) checks the classification of calls of all 38 methods on the updated image and transfers the previous proof for 22 bodies. See [list of obligations of the previous assembly](../ir/README.md). For the rest of the 16, there is no overall proof from PC 0 to the result. In particular, for arbitrary input, the `QuoteFrame` preconditions are not derived from the pool state and calculation to PC 7190. For `exchange`, you still need to match real token calls and vault changes to the `fill` ratio, events, and all failure branches. Input and withdrawal of liquidity also require end-to-end proof. Playing four specific PC 0 queries in the `IR.View` does not cover these obligations.

**Uniswap V1.** Used by [runtime](../ir/uniswap.runtime.hex). [Interface.lean](Interface.lean), [Total.lean](Total.lean), and [V1.lean](V1.lean) associate the 34 method and empty call with the operations table. `protocolAtPC0` proves the performance result in the AMM model for any input and the absence of `unsupported` in all extensions. The conditions for the mathematical effects of individual operations are given in `obligation`. These include assumptions about external transfers, financing, and placement of LP balance sheets. [History.lean](History.lean) matches execution histories with the `reaction` response tree, including nested calls, revert, static mode, and a separate step limit exhaustion outcome. External programs must have complete answer trees. Synchronous reads use an oracle. Economic invariants in arbitrary callbacks, price consistency in reading during an exchange, and intercontract order of events remain outside these theorems.

Both models assume sufficient gas and use the EVM’s own part semantics with aligned word memory. Gas, stack limit, the equivalence of consensus EVM interpreters and the correctness of an arbitrary bytecode generator have not been proven. Changes to bytes require a new check. The folder name reflects the purpose of the experiment.

## Measurement and launch

The gas is derived from Anvil Cancun receipts. [34 Curve calls](curve.gas.json) compared results and observed state, including four expected reverts. [main series V1](../ir/uniswap.gas.json) 23 calls. Additional experiments with accuracy are not included in the table.

| Version. | Runtime, byte | Deployment | Successful calls | All calls |
|---|---:|---:|---:|---:|
| 3pool, historical | 21 199 | 4 853 946 | 2 418 528 | 2 632 674 |
| 3pool, former IR | 19 173 | 4 422 487 | 2 322 194 | 2 486 460 |
| 3pool, two-point check | 19 641 | 4 523 708 | 2 331 483 | 2 497 076 |
| V1, historical | 12 440 | 2 734 471 | 1 618 712 | 1 618 712 |
| V1, current | 4 568 | 1 037 337 | 1 557 698 | 1 557 698 |

Verification added 468 bytes and 1 327 gas on eight calls, including one revert at the minimum payout. For the rest of the 26, the difference from the previous build is zero. The decrease in the number of successful calls compared to the historical 3pool was 3,60%. This is a result on a specific load.

Starting from the root of the project with [experimentation](../README.md) is done like this.

```sh
cd experiment
./full/verify.sh
```

If IR dependencies are already reassembled and current, `./full/verify.sh --reuse-ir` is available. The script reassembles Curve with verification, performs measurements, and compiles all Lean files in that folder. [Audit.](../amm/audit.py) via `#print axioms` allows only `propext`, `Classical.choice`, and `Quot.sound` in the dependencies of public theorems. In this version, 157 public theorems dependencies from 36 Lean files are tested. The success of the script refers to the listed statements.
