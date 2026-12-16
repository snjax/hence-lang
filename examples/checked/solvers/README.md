# Bounded integer iteration

```text
contract Root {
  external checked refine(v: Nat, n: Nat) = iterate(v, 64, (v + n / v) / 2)
}
```

The first method argument supplies the initial value. Each step evaluates the expression with the latest value of that argument, keeping the remaining inputs constant. Each binary operation uses the [checked arithmetic rules](../README.md). A fault at any step reverts the entire call with empty data.

A step can name intermediate values. The [factored invariant](factored/Invariant.fem) has the same checked operations as [the expanded formula](Invariant.fem).

```text
iterate(d, 255, {
  let product = d * d / a * d / b * d / c
  let numerator = (u + 3 * product) * d
  return numerator / (v * d + 4 * product)
})
```

The bindings are pure. Each name must be fresh and used, so an unused failing operation cannot disappear. Up to 16 bindings can refer to parameters and earlier bindings. Substitution stops if a step would expand beyond 2,048 expression nodes. The compiler chooses which values to keep on the stack. See the [pool package commands](../../../scripts/fem.md#протоколы-из-нескольких-файлов) to check the whole contract with these files.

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

## Replace an existing loop and keep its callers

```sh
python3 scripts/test_three_solver.py --out .work/Relinked
python3 scripts/test_three_solver.py --baseline --out .work/RelinkedBase
python3 bench/three_math.py --auto
```

The first command rebuilds the three-coin runtime with the updates from [Invariant.fem](Invariant.fem) and [Reserve.fem](Reserve.fem). The second disables schedule search. Both rerun Lean with zero trust and replay the generated module through `leanchecker`. The output directory contains the candidate `runtime.hex` and `Relinked.lean` with its exact bytes. To try an edit, pass `--invariant FILE` or `--reserve FILE`.

[IR.Checked.Replacement](../../../FormalEVM/IR/Checked/Replacement.lean) maps source parameters to the stack left by a caller. For example, D receives `d,u,v,a,b,c` instead of the order in its source. The compiler may change operand order, share intermediates and relocate jumps. Lean checks the final schedule, the stopping rule, the stack preserved for subsequent iterations and the actual byte ranges. The [three-coin binding](../../../FormalEVM/ThreePool/Math/Auto.lean) reuses an existing proof of each update's mathematical meaning. Its reference schedule serves only to identify the recurrence. It does not constrain the deployed instruction sequence. Changing the coefficient from 3 to 2 produces a valid standalone update which fails the check against that recurrence. Other controls change an opcode, a proposed schedule, the count, the tolerance and the parameter mapping.

With the compact dispatcher, the optimized image occupies 8553 bytes. The hand-scheduled candidate uses 8563 bytes and the direct compiler uses 8624. D starts at PC 7908 in all three images. The y routine starts at PC 8260 in the optimized image, 8266 in the hand-scheduled version and 8331 in the direct version. Both routines can revert at 56. The certificate covers coefficient preparation, recurrence, checked failures and exact gas in both routines at those positions. It requires word inputs, room for 25 stack words above the caller's suffix and a valid return destination. The file proves the shared rejection handler separately. Entry from public methods, the rest of the pool, deployment and economic properties are outside this certificate.

The [full pool](../../historical/ThreePool.md) uses these optimized loops in its deployed runtime. Its separate verifier checks both source strings against the linked recurrences.

The last command isolates the two routines in a test wrapper on Anvil Cancun, using code installation without a deployment transaction. The wrapper carries a sentinel on the caller's stack. It checks 202 inputs in each version against independent integer calculations and the Lean gas function. The linked offsets in this small wrapper need wider jumps to the rejection handler. Its fragment sizes and absolute gas prices apply to this harness only.

| Routine and outcome | Cases | Cheaper | Equal | Costlier | Change in fragment gas |
| --- | ---: | ---: | ---: | ---: | ---: |
| D success | 36 | 35 | 1 | 0 | −4335 to 0 |
| D revert | 65 | 3 | 62 | 0 | −17 to 0 |
| y success | 58 | 58 | 0 | 0 | −144 to −12 |
| y revert | 43 | 0 | 42 | 1 | 0 to +118 |

Search scores successful execution. An alternative evaluation order can reach a failing operation later, as one y case shows.
