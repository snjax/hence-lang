# Development workflow

Developers and agents follow the same workflow. Read the [release requirements](../TASK.md). For contract development, follow the [npm quickstart](index.md#install-hence). To change the engine itself, use Python 3.11+ and the Lean and Lake versions selected by [lean-toolchain](../lean-toolchain). From the project root, run `export PATH="$PWD/bin:$PATH"` to test working-tree edits. Rebuild and [test the npm package](../npm/README.md) before distributing changes. For parallel work, give each branch its own `git worktree`, `.lake` and `.work` directories.

Review [bytecode conformance](conformance.md) for each profile's guarantees about trailing calldata, storage preservation and reentrancy.

## First build

Choose a fresh directory for each build. Keep the previous package for comparison.

```sh
export LEAN_NUM_THREADS=3
hence explain examples/checked/Square.hence --engine alpha
hence build examples/checked/Square.hence .work/Square --engine alpha
hence verify examples/checked/Square.hence .work/Square --engine alpha
```

`explain` reports the profile and methods recognized by the parser. The `build` command creates a package with a checked certificate. For independent verification, run `verify` with the approved source from your branch and the same flags. Avoid executing Lean files from an incoming package directly.

For changes to external calls, run `python3 scripts/test_publication.py --anvil` and `python3 scripts/test_flash_source.py`. The [reentrancy guide](reentrancy.md) explains publication modes, dependency requirements and negative tests.

For [Fixed contracts](../examples/fixed/README.md), specify the engine and trust mode explicitly.

```sh
hence build examples/fixed/Token.lean .work/Token --engine fixed --trust native --gas
hence verify examples/fixed/Token.lean .work/Token --engine fixed --trust native --gas
```

Inspect `creation.hex`, `runtime.hex`, `abi.json`, hashes and certificate premises. Review each entry in `assumptions.json` if present. The release permits Lean native evaluation and trusted answers from Z3 and cvc5. Record the mechanisms that the verification report actually lists.

## Measuring rebuilds

For direct Auto packages, the CLI asks Lake for the parser first. After regenerating the certificate it requests the imports of that certificate and the independent delivery statement, including the matching constructor rules. Only local module names on the verifier's allowlist are eligible. Lake can reuse unchanged project modules. Every verification still reads the approved source, reconstructs the proof from the package and checks the complete delivery theorem. Linked proofs can require additional modules.

On Linux, compare the first build, an unchanged rebuild and an edit to one method with the same ABI. Each stage runs a fresh build and an independent verification under `--trust native`. The Auto examples change one arithmetic coefficient. The Token variant spends even an unlimited allowance.

```sh
python3 -B bench/test_rebuild.py
LEAN_NUM_THREADS=2 python3 -B bench/rebuild.py Surcharge ProRata Token > /tmp/hence-rebuild.json
```

For a cold measurement, start in a fresh worktree and use `--cold` with a single case. This checks that the project's `.lake/build` directory does not exist. It leaves the toolchain and system caches alone.

```sh
git worktree add --detach ../hence-cold HEAD
cd ../hence-cold
LEAN_NUM_THREADS=2 python3 -B bench/rebuild.py --cold Surcharge > /tmp/hence-cold.json
```

Use `wall_s` for elapsed time. The subprocess events include Lake preparation, parsing, Lean compilation and kernel replay. Some events overlap. `largest_child_rss_kib` measures the largest child process, excluding the combined memory of concurrent processes. `theorem_declarations` counts explicit theorems and lemmas in the generated files. Tactic subgoals can vary independently. `trusted_facts` counts additional dependencies of the delivery theorem by provider.

Each measured run must compile and replay Expected, Certificate and Request. The unchanged rebuild must reproduce every package file. The edit must change both code images. The benchmark then checks rejection of the stale package and a mixed package containing an old proof input, even after updating its public hash where applicable. The benchmark only observes verification and never caches a proof result.

## Verification of specification changes

In [SpendingLimit](../examples/fixed/SpendingLimit.lean), lower the limit per debit from 10 to 9. First verify that the new specification rejects the old package. Check that the failure is a specification mismatch.

```sh
src=examples/fixed/SpendingLimit.lean
mkdir -p .work/v2
next=.work/v2/SpendingLimit.lean
sed 's/n ≤ 10/n ≤ 9/' "$src" > "$next"
hence build "$src" .work/Limit10 --engine fixed --trust native
hence verify "$src" .work/Limit10 --engine fixed --trust native
# The next command should fail.
hence verify "$next" .work/Limit10 --engine fixed --trust native
```

Build and verify the revised contract in the same shell.

```sh
hence build "$next" .work/Limit9 --engine fixed --trust native
hence verify "$next" .work/Limit9 --engine fixed --trust native
```

Start both versions with 12 available units. After `spend(10)`, the original has 2 left. The revision returns `AboveLimit(10)` and keeps all 12. Repeat from a fresh balance of 3. In the revision both limits fail, so check error precedence. Both versions must return `Insufficient(sender, 3, 10)`. Compare the complete revert data, check that state is unchanged and confirm that no logs survive the revert.

## How to change the engine

1. Save a minimal reproducer and the expected result. Identify where the failure occurs in parsing, planning, bytecode generation, execution verification or invariant checking.
2. Spend at least 80% of the work on the compiler and automated prover. Use manual proofs only to diagnose failures, with a 20% ceiling. Once the cause is clear, fix the general rule. Avoid special cases keyed to contract names or addresses.
3. Test the original input, a modified specification and a negative control. For instance, change a field or reorder methods. Then corrupt an error argument in the bytecode and verify that the semantic check catches it.
4. Before comparing gas, check return data, reverts, logs and state changes. Measure code size, deployment gas and call gas on identical workloads. Record every regression.

After a change to the tactics of the Core engine, build its library and compare the work for some paths with the stored numbers:

```sh
python3 -B scripts/core_native.py
python3 -B untrusted/core_costs.py --jobs 4
```

A rule can make a path several times dearer while it is still proved, and no other check notices this. The command names every path whose work changed by more than a fifth. It fails if one takes more than twice the work or is open. The numbers are heartbeats, so they do not depend on the machine. With `--long` it also runs the hard paths, which take minutes. If the change is worth its cost, store the new numbers with `--write` and commit `tests/core/costs.json`.

For changes to delegated transfers, start with the following focused checks. The last command requires Anvil with Cancun support.

```sh
python3 -B scripts/test_pair_replay.py
python3 -B scripts/test_fixed_delegated_guards.py
python3 -B scripts/test_fixed_delegated_gas.py
```

Run the full regression suite before merging. Set `FIXED_ANVIL=1` to include Anvil scenarios.

```sh
FIXED_ANVIL=1 python3 -B scripts/compiler_regressions.py --linked
```

For a frozen beta candidate, follow the [independent round procedure](pair-round.md). The outside author starts from a separate [brief](pair-brief.md). The ordinary holdout suite covers earlier rounds.

## How to read the result

- With `--gas`, the `frame` field gives a sufficient gas budget under the report's assumptions. Deployment and the intrinsic transaction cost, including calldata, are separate. A value of `unknown` means the verifier has no checked bound.
- Replaying a journal validates one history. For arbitrary inputs, inspect the general theorem and its premises, including call validity, post-deployment state and storage key separation.
- The ABI specifies the shape of the call. Claims about actual balances require a linked provider and a proof of its behavior. See the [CLI reference](../scripts/hence.md) for profile coverage.
- On failure, save the Git revision, command, tool versions, input and first Lean error. Rerun the focused test with a clean output directory. Keep verification enabled.
