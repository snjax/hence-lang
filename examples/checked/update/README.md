# Checked expressions over named storage

`Pair.hence` updates two slots in parallel. Each right hand side reads the incoming
state. In `y = x`, the identifier `x` denotes its value at entry. The return
expression sees committed fields. A local such as `sum` keeps the value it
captured before the writes.

`Clock.hence` uses the actual block timestamp and a bounded iteration.
`PoolView.hence` chains two iterations to price a three-asset trade using eight
slots and a changing amplification factor. The helper `let r = less(x, y)`
produces 1 for x < y and 0 otherwise. The checked arithmetic and convergence
rules are the same as for [pure pipelines](../pipeline/README.md).

The declaration `i: UInt via int128` exposes an ABI `int128` while keeping
the mathematical index nonnegative. Canonical negative integers and words
with incorrect sign extension revert before any storage reads. This syntax
accepts only indices in the range 0 through 2¹²⁷−1. The three-way `pick`
calls in the formula further restrict coin indices to 0, 1, or 2.
The public signature is `get_dy(int128,int128,uint256)`, selector `0x5e0d443f`.

## Build and independently check

Run in a checkout with the pinned Lean toolchain. Each build needs a new output directory.

```sh
python3 scripts/hence.py explain examples/checked/update/Clock.hence
python3 scripts/hence.py build examples/checked/update/Pair.hence .work/Pair
python3 scripts/hence.py verify examples/checked/update/Pair.hence .work/Pair
python3 scripts/hence.py build examples/checked/update/Clock.hence .work/Clock --engine update --layout examples/checked/update/Clock.layout.json
python3 scripts/hence.py verify examples/checked/update/Clock.hence .work/Clock --engine update --layout examples/checked/update/Clock.layout.json
python3 scripts/hence.py build examples/checked/update/PoolView.hence .work/PoolView --layout examples/checked/update/PoolView.layout.json
python3 scripts/hence.py verify examples/checked/update/PoolView.hence .work/PoolView --layout examples/checked/update/PoolView.layout.json
python3 scripts/test_hence.py --engine update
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

## A source method in a 38-method runtime

The separate linker embeds `PoolView.hence` into the three-asset candidate.
The [named storage declaration](../../../Hence/ThreePool/Bindings.lean)
defines each field and its value in physical order. The linker looks up the
fields read by the source method in that order. An optional `--layout`
asserts a second, independently supplied slot map. A mismatch stops the build.

```sh
lake env lean --trust=0 scripts/TestUpdateFilters.lean
python3 scripts/linked_update.py examples/checked/update/PoolView.hence --out .work/LinkedUpdate
python3 scripts/linked_update.py examples/checked/update/PoolView.hence --layout examples/checked/update/PoolView.layout.json --verify .work/LinkedUpdate --controls
python3 bench/gated_update.py .work/LinkedUpdate --check
python3 bench/three_pool_runtime.py --view .work/LinkedUpdate --check
```

The linker inserts the generated method before resolving jump labels.
The verifier rebuilds the Lean statement from source bytes, runtime bytes,
the approved field keys and an untrusted plan. It checks the resulting ABI,
proof dependencies and replay with `leanchecker`. The optional `--controls`
for PoolView include seventeen changes targeting the gate, quote entry and return,
the inferred checks, a permutation of valid slot keys, read and write paths,
address width, the shared static read, the donation lock, the ramp routine and all three callers.
Each check proves rejection by the corresponding validator. The statement
`IR.Checked.Update.Gated.Certified` covers the transient lock, the routing
table and the value and length guards for all 38 selectors. For `get_dy`
it also covers execution from PC 0 through the ABI response for every gas
budget with the installed runtime at a non-precompile address and stored
values in the word range. Unknown selectors are handled by
`IR.FixedEntry.Checked.unknown` on an open gate.

### Checks before reading storage

The linker can reject some calldata before touching storage. The
[filter](../../../Hence/IR/Checked/Update/Filter.lean) inspects strict
operands in all stages. It preserves known inputs and constant lower bounds
between iterations and treats solver results as unknown. Repeated checks
are emitted once. It leaves the full calculation and its checks in place.

For PoolView it infers `i != j` and `dx < 2^197`. Every selected multiplier
is at least 10^18. A larger input necessarily overflows a checked product
even at this minimum rate. The bit bound is conservative. Smaller amounts
can still overflow. `Gated.Certified.early` proves that a rejection implies
the source would return no result for any storage values and timestamp.
The exact path proof checks both the comparison and the branch destination.

### Scope

The certificate covers 28 method bodies in this image. The verifier lifts
the selected paths from the final runtime, including the shared time-dependent
calculation, and checks their exact offsets against the ABI table.

| Scope | Methods | Conditions and claims |
|---|---|---|
| Checked source | `get_dy` | `Record.Bound` proves the field selection, evaluation of successful quotes and absence of writes. |
| Storage projections | `coins`, `balances` and 12 scalar getters | `Projection.represents` relates the getter slots to the same stored record for ABI-representable values. |
| Local writes | `revert_new_parameters`, `revert_transfer_ownership`, `kill_me`, `unkill_me` | The stored record must match the DSL state. Successful writes preserve slots outside the record. |
| Proposals | `commit_new_fee`, `commit_transfer_ownership` | Checks argument width before acquiring the transient lock, then proves state transitions and encoded logs. |
| Applying changes | `apply_new_fee`, `apply_transfer_ownership` | The two queued fees must fit words and the queued owner must fit an address. Both event encodings are checked. |
| External reads | `admin_balances`, `donate_admin_fees` | Coin addresses and balances must fit their ABI types. The proof follows actual static child calls. Delegated writes require the transient gate in the storage owner's code. |
| Amplification | `A`, `ramp_A`, `stop_ramp_A` | All three methods use the same certified routine. The two amplification values and two timestamps in storage must fit words. |

These claims use an installed runtime at a non-precompile address. Each
action relies on the declared storage representation. The 10 other bodies
and creation procedure are outside this certificate. Rechecking a changed
image can succeed if only unconstrained bytes changed. The [measurement table](../../../bench/results/gated_update.tsv)
pins the default generated image. Its Anvil test deploys with eight constructor
arguments, probes `A`, `fee` and `balances`, and exercises the lock using a
delegate frame with a transient flag set. It repeats the same synthetic
reserve and ramp cases as above. The comparison against
`DSL.ThreePool.Math` is limited to the tested inputs. The benchmark checks
a supplied package against the default proposal and runs the gas model.
Use the separate `--verify` step for kernel replay.

The [historical comparison](../../../bench/results/history/three-pool-linked-update.json)
uses the same installed runtime with real deployments of three coins, a
liquidity token and the pool. It exercises 34 transactions against the
historical reference. The `pool` measurement keeps the reference tokens
and isolates the change to the pool, while `linked` also replaces the tokens.
The comparison checks returns, logs, normalized internal calls, storage and
additional probes. The harness strips 63 successful identity precompile
copies in the reference trace. All transactions, including refusals, retain
their actual gas charges. This test reads only `runtime.hex` from the package
and pins its SHA-256. Use the replay command above to check the proof.
