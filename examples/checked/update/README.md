# Checked expressions over named storage

`Pair.fem` updates two slots in parallel. Each right hand side reads the incoming
state. In `y = x`, the identifier `x` denotes its value at entry. The return
expression sees committed fields. A local such as `sum` keeps the value it
captured before the writes.

`Clock.fem` uses the actual block timestamp and a bounded iteration.
`PoolView.fem` chains two iterations to price a three-asset trade using eight
slots and a changing amplification factor. The helper `let r = less(x, y)`
produces 1 for x < y and 0 otherwise. The checked arithmetic and convergence
rules are the same as for [pure pipelines](../pipeline/README.md).

The declaration `i: Nat via int128` exposes an ABI `int128` while keeping
the mathematical index nonnegative. Canonical negative integers and words
with incorrect sign extension revert before any storage reads. This syntax
accepts only indices in the range 0 through 2¹²⁷−1. The three-way `pick`
calls in the formula further restrict coin indices to 0, 1, or 2.
The public signature is `get_dy(int128,int128,uint256)`, selector `0x5e0d443f`.

## Build and independently check

Run in a checkout with the pinned Lean toolchain. Each build needs a new output directory.

```sh
python3 scripts/fem.py explain examples/checked/update/Clock.fem
python3 scripts/fem.py build examples/checked/update/Pair.fem .work/Pair
python3 scripts/fem.py verify examples/checked/update/Pair.fem .work/Pair
python3 scripts/fem.py build examples/checked/update/Clock.fem .work/Clock --engine update --layout examples/checked/update/Clock.layout.json
python3 scripts/fem.py verify examples/checked/update/Clock.fem .work/Clock --engine update --layout examples/checked/update/Clock.layout.json
python3 scripts/fem.py build examples/checked/update/PoolView.fem .work/PoolView --layout examples/checked/update/PoolView.layout.json
python3 scripts/fem.py verify examples/checked/update/PoolView.fem .work/PoolView --layout examples/checked/update/PoolView.layout.json
python3 scripts/test_fem.py --engine update
```

By default the field keys are 0, 1, … in declaration order. The optional JSON
map must supply a distinct key in 0 through 65535 for each field. The checker
requires the approved map on both commands. The source admits one method, up
to 15 fields and up to 16 operands in total, counting fields, timestamp and
arguments. Slot values start at zero. Each field may be assigned once.
A view must omit assignments. Checked arithmetic faults revert before any
write. A successful computation requiring writes faults in a static frame.

For embedding, `backend.pipeline.compile_method(details, layout)` consumes
the AST from `scripts/checked_update.py`'s `describe`. The emitter expects a
fallthrough with the arguments followed by the return PC on the stack and
empty memory. After linking, call `method.bind(image.labels, label=...)`.
`IR.Checked.Update.checkedCut` accepts a read path from an arbitrary entry frame.
It verifies the index guards. `IR.Checked.Update.cut` starts after those guards.
`IR.Checked.Update.accepts_iff` connects the guards with `DSL.Fixed.Header`
decoding and the nonnegative index requirement.
The standalone `IR.Checked.Update.Certified` theorem covers deployment and
frame execution for all calldata, gas budgets and storage words, assuming
the installed runtime at a non-precompile code address. It includes exact
SSTORE costs, the stipend guard, rollback and ABI failures.
`Certified.refines` projects this equation onto an unchanged journal on
failure or the exact field writes and one return word on success.

## Reproduce the measurements

```sh
python3 bench/stateful_pipeline.py --check
python3 bench/stateful_pipeline.py --check --packages .work
```

The first command replays certificates. The second uses deliveries already
verified above, reconstructs proposed bytes and certificate text and skips
the repeated kernel check. Both run Anvil Cancun. The [table](../../../bench/results/checked_update.tsv)
lists deployment gas including intrinsic gas. Frame gas excludes the caller
and transaction overhead. Calls use a forwarding contract with a fixed child
budget. `exact` and `short_gas` are direct calls on snapshots at the first
success threshold and one gas below it. Pair first spends 24500 gas and
requires at least 26676, because even a warm zero-to-zero SSTORE requires
more than 2300 remaining gas. The failed trial rolls back the first write.

Each trace is checked against a Python reference and the exact Lean bill,
including resulting storage. Pair and Clock run from deployment without
state overrides. PoolView uses synthetic reserves and ramp parameters written
with Anvil's storage setter. Its six ordered pairs and failure cases are
compared with `DSL.ThreePool.Math.ramp` and `getDy` on the measured inputs.
This is a differential test of one view. It covers neither a pool
initialization procedure nor swaps or a complete historical deployment.
