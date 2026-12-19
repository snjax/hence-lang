# A weighted pool with a 25% weight

[Smoother.hence](Smoother.hence) stores an integer value of `level`. Every successful `observe(sample)` assigns and returns `⌊(3·level + sample) / 4⌋`. In the source, two integer averages are recorded. [The fused theorem](../../Hence/DSL/Examples/Smoother.lean) proves the equality of formulas for all natural numbers. Both middle operations in bytecode allow inputs up to a maximum of `uint256`.

## History's margin of error

The countdown starts from zero. For the same sequence of observations, we determine the exact mean recurrently as `q₀ = 0`, `qᵢ₊₁ = (3·qᵢ + sampleᵢ) / 4` without rounding. In Lean, a natural numerator and denominator `4^k` are sufficient for this. After any `k` successful updates

```text
0 ≤ qₖ − level ≤ 3·(1 − (3/4)^k) < 3
```

This limit is reached for each `k`. No matter how many times you call `observe(3)`, the value will remain zero. The exact average is approaching three. In general, an increase of 1-3 units is lost, and a decrease of one unit immediately changes the result. When choosing a unit of measurement, it is important to consider this effect.

[Proof for bytecode](../../Hence/Proof/Cell/Smoother.lean) recovers inputs from actual calls and responses after successful deployment. Reads and revert calls, including gas shortages, do not add to observations. For the history at the maximum boundary, it is proven that all updates do indeed complete successfully with the specified budget.

## Reproduction

From the root of the project, execute

```sh
lake build Hence.Proof.Cell.Smoother
python3 scripts/cell.py examples/smoothing/Smoother.hence --controls
```

In the compact version of [test-pattern](Smoother.lean.in), a deployment with an empty access list costs 70 825 gas. For successful recording with the correct input and allowed state change, 22 249 frame gas is enough without the transaction overhead. The limits of applicability of the model are described in [single-field contract profile](../cells/README.md).
