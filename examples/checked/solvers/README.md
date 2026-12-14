# Bounded integer iteration

```text
contract Root {
  external checked refine(v: Nat, n: Nat) = iterate(v, 64, (v + n / v) / 2)
}
```

The first method argument supplies the initial value. Each step evaluates the expression with the latest value of that argument, keeping the remaining inputs constant. Each binary operation uses the [checked arithmetic rules](../README.md). A fault at any step reverts the entire call with empty data.

The optional fourth argument sets the absolute tolerance in units of the result. The default is 1. Use any decimal constant from 0 through 2²⁵⁶−1. For example, `iterate(x, 255, x / 2, 0)` waits for equality. The method returns the **new** value when the absolute difference between successive values is at most the tolerance. It also returns the last new value at the decimal iteration limit (1 through 255). The ABI returns one word without indicating which stopping rule applied.

The [comparison proof](../../../FormalEVM/IR/Checked/Within.lean) covers both endpoints of the unsigned word range. The compiler specializes tolerances 0 and 1. For a wider band it computes the absolute difference first, so testing a tolerance near the word limit cannot overflow.

This certificate establishes exact agreement with that iteration for all inputs, including a repeating sequence or an early arithmetic failure. A bound on error relative to an ideal real solution would require a separate theorem. For instance, `refine(1, 3)` returns 2 after one step even though the floor of the square root is 1.

## Run and verify

```sh
python3 scripts/checked.py examples/checked/solvers/Root.fem --solver --out .work/Root
python3 scripts/checked.py examples/checked/solvers/Root.fem --solver --verify .work/Root --controls
python3 scripts/test_solver.py
```

[`IR.Checked.Solver.Certified`](../../../FormalEVM/IR/Checked/Solver.lean) binds the source bytes, limit, tolerance, schedule, selector, creation and runtime bytecode. It covers constructor value refusal, deployment costs, all calldata and all gas budgets. The exact price in `IR.Checked.Solver.bill` depends on the steps taken and any first failing operation. The meter in the package records the limit. The verifier checks the package against an independent request reconstructed from the source and supplied data. The tests include changing the countdown, branch target, hidden counter and method body.

## Embed a loop

```python
from backend.checked import compile_loop
from backend.generate import Image

v, n = ("arg", 0), ("arg", 1)
body = ("div", ("add", v, ("div", n, v)), ("lit", 2))
block = compile_loop(2, body, 64, epsilon=1)
image = Image()
image.emit("STOP fail: DEST 0 0 REVERT")
block.emit(image, label="refine", reject="fail")
runtime = image.link()
pc, reject = image.labels["refine"], image.labels["fail"]
plan = block.plan_lean()
```

Prove `IR.Checked.Loop.block runtime pc reject arity limit expr plan epsilon = true` by `decide +kernel` for the original update AST and the final linked image. [The loop proof](../../../FormalEVM/IR/Checked/Loop.lean) checks the supplied schedule once and reasons by induction on the remaining count. Each update must leave the seed, hidden count and fixed inputs intact under the result. The checker verifies the countdown, branch, cleanup and dynamic return separately. The code contains a single copy of the body.

`Loop.sound` takes a stack of word arguments followed by a valid return PC and up to 999 words of caller data. On success the callee jumps back with the result above the same caller data and with unchanged memory. Failure reaches the rejection label. `Loop.execute` composes the block with the world interpreter given a verified rejection handler. The generator has the same bounded search as [single expressions](../README.md). In particular, a high arity or deep expression can exhaust stack access during planning.

## Measure

```sh
python3 bench/toolchain.py
python3 bench/checked_solver.py --check
```

The [measurements](../../../bench/results/solvers.tsv) compare the direct and optimized schedules on Cancun. Deployment includes transaction intrinsic gas. Call prices exclude it. Each case number indexes the vectors in [the benchmark](../../../bench/checked_solver.py) starting at one. A separate integer implementation computes the expected result, number of attempted updates and reason for stopping. The harness compares results and exact frame prices with Lean and transaction receipts. It also tests deployment with value, trailing calldata, five ABI refusals and the exact gas cutoff for the first successful call. By default both schedules undergo fresh kernel verification and replay. `--packages DIR` uses existing `DIR/{base,opt}/NAME` packages and skips replay.

| Example | Case | Runtime bytes | Deployment gas | Call frame gas |
| --- | --- | --- | --- | --- |
| Invariant | 11 updates | 346 → 275 | 128061 → 112709 | 10454 → 7649 |
| Reserve | 5 updates | 164 → 164 | 88715 → 88715 | 1765 → 1765 |
| Root | 64 updates, limit | 111 → 104 | 77275 → 75763 | 11752 → 10152 |
| Cycle | 3 updates, limit | 94 → 94 | 73597 → 73597 | 470 → 470 |
| Exact | 255 updates, limit | 80 → 73 | 70585 → 69071 | 24066 → 17691 |
| Band | difference 513, one update | 100 → 100 | 74887 → 74887 | 240 → 240 |

`Invariant` and `Reserve` use the D and y integer iterations from the [three-coin model](../../../FormalEVM/DSL/ThreePool/Math.lean). The seed comes first. For D the usual seed is the sum S of normalized reserves. The next three arguments are three times each normalized reserve, `u = 3*A*S` and `v = 3*A - 1`. For y, the caller supplies the coefficients b, c and D. The certificates cover arbitrary supplied words. Preparing those coefficients and executing the surrounding pool operations remain separate obligations. `Cycle` demonstrates returning the last value of an oscillating sequence.
