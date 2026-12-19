# Several iterations in one checked expression

A method uses immutable names between successive calls to `iterate`. The seed name
denotes the changing value inside that one call. The iteration returns the new
value once the absolute change is at most the tolerance (one by default), or
the last update at the cap. The cap is a decimal constant from 1 through 255.
An optional fourth argument sets a tolerance from zero through 2^256 − 1.

`external checked` requires every arithmetic intermediate to be a nonnegative
integer below 2^256. Division rounds down. A zero divisor, underflow or overflow
reverts with an empty payload. A failed `require x != y` has the same result.
These checks specify the outcome. Independent calculations can be reordered.
A binding `let r = pick(i, a, b, c)` evaluates all three alternatives and
selects one of them for i in 0, 1, 2. Any other index reverts.

The parser accepts one method, 1 to 16 uint256 arguments, up to 64 statements,
and one word of output. At least one iteration is required. An expanded local
expression is limited to 512 nodes. Each boundary can retain up to 15 values
alongside the latest iteration result. The bounded search can fail to schedule
an expression within the stack constraints. Neither gas nor size optimality
is a theorem.

## Reproduce

Run these commands from the checkout root.

```sh
python3 scripts/test_pipeline.py
python3 scripts/pipeline.py examples/checked/pipeline/Distance.hence --out .work/Distance --controls
python3 scripts/pipeline.py examples/checked/pipeline/Distance.hence --verify .work/Distance
python3 scripts/pipeline.py examples/checked/pipeline/Quote.hence --out .work/Quote
python3 bench/checked_pipeline.py --check
```

`--objective size` changes the search priority. `--iterations N` sets a cost
estimate per loop during search. The certificate uses actual execution counts.
`--baseline` limits the scheduler and may fail for wide examples. Verification
can replay a supplied schedule without searching for it again.

`backend.pipeline.compile_pipeline(arity, stages, ast)` accepts the data returned
by `scripts/pipeline.py`'s `describe`. Call `block.emit(image, label=..., reject=...)`
on a backend image. After linking, `block.bind(image.labels, label=...).plan_lean()`
refers to the final PCs. The stack starts with the arguments followed by the
caller's return PC and a tail. The block replaces the arguments and PC with
one word at that destination, leaving the tail and memory unchanged. The
caller must provide a valid return destination, sufficient stack room and the
revert site at `reject`. See `IR.Checked.Pipeline.sound` and `.execute`. For
a standalone deployment, `.certify` binds the bytes of the source, constructor
and runtime and includes malformed ABI, gas exhaustion and arithmetic failures.

## What the examples cover

`Distance` chains two integer root computations. `Quote` computes a three-asset
quote from eight integers including reserves, current amplification and fee.
It normalizes the units 18/6/6 before computing D and y. The indices can be
any distinct pair in 0 through 2. The example is a pure function and does
not implement the stateful pool ABI.

The kernel checks the emitted program against the parsed expression for all
inputs. A separate test compares 34 vectors with `DSL.ThreePool.Math.getDy`
and measures both examples in Anvil. The [table](../../../bench/results/pipeline.tsv)
reports frame gas without transaction intrinsic gas, and deployment receipts
including it. Update counts follow the reference evaluation order. A checked
failure can stop earlier in a different schedule. The command tests five ABI
refusals per contract and groups them in one row.
