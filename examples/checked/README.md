# Checked arithmetic

Use `external checked` when an intermediate outside the unsigned 256-bit range must revert the entire call. Ordinary `external pure` formulas retain their existing mathematical semantics.

```text
contract Split {
  external checked portion(quantity: Nat, basisPoints: Nat) = quantity * basisPoints / 10000
}
```

This profile accepts one pure method with 1–16 distinct `Nat` arguments, decimal word literals, parentheses and the four binary operators. Arithmetic uses naturals with a check at **each** operator. Addition and multiplication can exceed the word bound. Subtraction requires a nonnegative difference. Division requires a positive denominator and rounds down. A failed check reverts with empty data. For example, multiplying the largest word by two in `portion` fails even though the quotient would fit.

A method can name intermediate values. The same syntax works inside a bounded iteration and in the internal ThreePool fee rule.

```text
contract Split {
  external checked portion(quantity: Nat, basisPoints: Nat) {
    let numerator = quantity * basisPoints
    let scale = 100 * 100
    return numerator / scale
  }
}
```

Each block allows up to 16 distinct bindings. Each binding must be used and may refer to parameters and earlier bindings. The expanded expression is limited to 2048 nodes when substituting bindings. A name adds no ABI parameter or storage slot. The compiler can keep, recompute or share its value. Lean checks the resulting bytes against the source.

The compiler evaluates constant arithmetic in expressions and loop updates before scheduling the stack. For example, `fee * (300 + 1) / (8 * 100)` gives the same plan as `fee * 301 / 800`. Lean checks the original expression for all arguments, including failures. The optimizer keeps `0 * (1 / 0)` as a failing expression and keeps the original multiplier in `fee * 6 / 16`. Cancelling the common factor would incorrectly accept some large inputs.

The ABI uses `uint256` inputs and output. A successful call returns one 32-byte word. All positive call values, wrong selectors and short payloads revert with empty data. Trailing calldata is accepted.

## Compile and verify

From the repository root, with the pinned Lean toolchain installed, run

```sh
python3 scripts/checked.py examples/checked/NextD.fem --out .work/NextD
python3 scripts/checked.py examples/checked/NextD.fem --verify .work/NextD --controls
python3 scripts/test_checked.py
```

The package contains creation and runtime hex, ABI, meter, a stack plan and a Lean certificate. Verification reconstructs the proof from the supplied source bytes, code bytes, prices and a closed set of plan instructions. It compares the supplied certificate and ABI to the reconstructed deliverables. It compiles fresh modules with `--trust=0`, checks the axioms of the requested statement and replays the proof with `leanchecker`. Code from the supplied certificate file is never executed.

[`IR.Checked.Certified`](../../FormalEVM/IR/Checked/Contract.lean) covers the constructor, deployment accounting and runtime on every calldata, call value and gas budget in the model. `meter.json` gives the successful frame price. `IR.Checked.bill` describes each refusal price, including the first failing arithmetic check in the selected schedule. Less gas than that price produces an exception. The control tests exercise changes to the source, bytes, schedule and meter.

## Embed a block

```python
from backend.checked import compile_ast
from backend.generate import Image

term = ("div", ("mul", ("arg", 0), ("arg", 1)), ("lit", 10000))
block = compile_ast(2, term)
image = Image()
image.emit("STOP fail: DEST 0 0 REVERT")
block.emit(image, label="portion", reject="fail")
runtime = image.link()
pc, reject = image.labels["portion"], image.labels["fail"]
plan = block.plan_lean()
```

Tuple and JSON array ASTs use zero-based arguments. In addition to the four operators, nodes may be `("arg", i)` or `("lit", n)`. Check `IR.Checked.check runtime pc reject arity expr plan = true` by `decide +kernel` against the original expression and the **final linked image**. [The relocation tests](../../scripts/test_checked.py) generate this obligation at three offsets.

[`IR.Checked.sound`](../../FormalEVM/IR/Checked/Validate.lean) applies with arbitrary memory, word arguments on the stack followed by a valid return PC and a tail of at most 999 words. Success jumps to that PC with the result above the unchanged tail. Failure reaches the rejection label. `IR.Checked.execute` lifts the path to the world interpreter when the label points at a verified rejection block. The enclosing program still has to establish entry, arguments, the continuation and rejection handler.

The generator explores stack schedules, reuses shared terms and specializes division by a positive constant. It may commute addition and multiplication. [The symbolic checker](../../FormalEVM/IR/Checked/Symbolic.lean) requires each possibly failing operation to occur in the source and requires exactly the source expression on the final stack. This also protects against a discarded speculative result causing a new failure.

The search is bounded and may fail for complex expressions. It prefers lower successful gas then fewer bytes for a nonzero one-byte rejection address. The checker supports other offsets. Search optimality is unproved. `--budget` bounds the A* expansion count. `--baseline` uses the direct tree schedule, including all division guards.

## Measured examples

[The table](../../bench/results/checked.tsv) compares two schedules of this compiler. It includes the full deployment cost and excludes transaction intrinsic gas from call frame prices. Arithmetic fault ranges cover the tested inputs. ABI refusals cost 54 frame gas. To reproduce the table using the pinned Anvil on Cancun, run

```sh
python3 bench/toolchain.py
python3 bench/checked_expr.py --check
```

The benchmark replays every package, deploys from scratch, compares an independent integer implementation and Lean's exact bill against call data, receipts and traces, and probes the first success with exactly enough gas and with one less. It includes an unsuccessful nonpayable constructor, positive call value, truncated and unknown selectors, trailing bytes and arithmetic boundaries. `--packages DIR` is a faster measurement-only mode for previously replayed `DIR/{base,opt}/NAME` directories.

`NextD` and `NextY` describe individual integer updates in the [historical three-coin model](../../FormalEVM/DSL/ThreePool/Math.lean). For `NextD`, the first three arguments are three times the normalized reserves. With amplification `A` and normalized sum `S`, `u = 3*A*S` and `v = 3*A - 1`. Each of the three divisions rounds separately. The optimizer computes the repeated product once, reducing runtime from 315 to 231 bytes, deployment from 121357 to 103179 gas and a successful call from 986 to 698 frame gas. `NextY` takes the already computed coefficients of its quadratic update. These certificates cover a single update per call. Loop termination, coefficient preparation, pool state transitions and token effects are outside the example contracts.

For complete bounded iterations, see [the solver examples](solvers/README.md). They use the same arithmetic profile and include the D and y loops with arbitrary supplied coefficients.
