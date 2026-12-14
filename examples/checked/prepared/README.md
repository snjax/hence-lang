# Local expressions before a bounded iteration

```text
contract Root {
  external checked root(x: Nat, y: Nat) {
    let seed = (x + y) / 2
    let product = x * y
    return iterate(seed, 64, (seed + product / seed) / 2)
  }
}
```

Only the first argument of `iterate` changes between updates. Every other name denotes its value at loop entry. For example, `let y = d` in [Reserve](Reserve.fem) starts the iteration at `d` while keeping `d` available as a constant. This example includes the two retained reserves, all intermediate floors in the coefficients and the complete integer recurrence for the third reserve. The caller supplies the invariant and amplification.

Every arithmetic operator here uses the [explicit checked profile](../README.md). An overflow, underflow or division by zero in a local expression or an update reverts the whole calculation. A successful call returns the first updated value within the optional absolute tolerance (default 1) or the last value at the iteration limit. See [bounded iteration](../solvers/README.md) for precise stopping semantics. The certificate proves the specified discrete calculation on all inputs. Convergence to a real solution and any bounds on economic error are separate questions.

## Rebuild and verify

```sh
python3 scripts/prepared.py examples/checked/prepared/Reserve.fem --out .work/Reserve
python3 scripts/prepared.py examples/checked/prepared/Reserve.fem --objective size --out .work/Compact
python3 scripts/prepared.py examples/checked/prepared/Reserve.fem --verify .work/Compact --controls
python3 scripts/test_prepared.py
```

The compiler proposes schedules for local expressions and the loop, considers sharing subexpressions and repeated literals, and chooses the physical order of the fixed arguments. The default objective minimizes estimated gas for successful updates, breaking ties by runtime size. `--iterations N` supplies a prediction for this comparison and defaults to the source limit. `--objective size` reverses the priorities. `--baseline` uses a straightforward expression tree. The search is bounded and gives no proof of global optimality. Its stack-only model can fail to find a program for larger expressions.

Every successful build includes a replay with `leanchecker`. The [source parser](../../../FormalEVM/DSL/Source/Prepared.lean) consumes the actual input bytes. The [checker](../../../FormalEVM/IR/Checked/Prepared.lean) verifies the proposed setup schedule, preservation of all required values and failures, and the loop's use of the reordered parameters. [The external certificate](../../../FormalEVM/IR/Checked/Prepared/Contract.lean) binds deployment and runtime including ABI rejection, return bytes, dynamic gas and every fuel budget. Verification reconstructs the request from the supplied source, bytes, prices and constrained plan, then compares the ABI. It requires no optimizer run. The same verifier accepts different valid optimizations.

A local name must be fresh, refer only to existing bindings and be used later. Bounds are 16 ABI words, 32 local expressions, 512 expanded expression nodes per local and 15 immutable words after deduplication. The counter is internal. It cannot be referenced by the source.

## Embed a block

`FormalEVM.DSL.Source.Prepared.describe` emits a JSON-ready value tagged `kind = prepared`. `scripts/prepared.py` exposes `compile_ast(details, **options)` for this value. The direct Python interface is `backend.prepared.compile_prepared(arity, seed, fixed, ast, limit, epsilon=1)`. Expression inputs are nested arrays or tuples as for [checked expressions](../README.md). Argument indices in `seed` and `fixed` refer to ABI inputs. In `ast`, index zero refers to the changing value and indices starting at one refer to the expressions in `fixed`.

Call `block.emit(image, label="compute", reject="deny")`, link the final image, and check `IR.Checked.Prepared.block code pc reject source plan = true` by `decide +kernel` using `block.plan_lean()`. The entry stack is the ABI arguments followed by a valid return address and an arbitrary caller suffix of up to 999 words. `Prepared.sound` gives a path to the rejection label or a return with one word and the original suffix. Memory is untouched. `Prepared.execute` covers all gas budgets in a world with a verified rejection handler.

## Cancun measurements

```sh
python3 bench/toolchain.py
python3 bench/checked_prepared.py --check
```

The [raw table](../../../bench/results/prepared.tsv) records 108 calls across the three settings. The harness compares an independent integer model, Lean's exact bill and Anvil receipts. It checks deployment with and without value, invalid calldata, trailing bytes, arithmetic failures and the first successful gas threshold in each run. Deployment includes transaction intrinsic gas. Calls below show execution gas only.

| Source and objective | Runtime bytes | Deploy gas | First success | Second success |
|---|---:|---:|---:|---:|
| Reserve baseline | 368 | 132845 | 2449 | 3436 |
| Reserve gas | 339 | 126573 | 2364 | 3351 |
| Reserve size | 338 | 126357 | 2370 | 3357 |
| Root baseline | 153 | 86357 | 423 | 6429 |
| Root gas and size | 135 | 82467 | 363 | 5544 |

The objective affects failure costs too. On Reserve input `(1,2,0,3)` the baseline checks zero amplification earlier and spends 175 gas. The gas-optimized and size-optimized versions spend 617 and 530 gas respectively, with identical empty reverts.
