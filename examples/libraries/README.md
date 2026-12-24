# Formula library

[PoolMath.hence](PoolMath.hence) defines four pure functions. The formula for a price in whole units is one line.

```hence
external pure ratio(x: UInt, y: UInt) = x / y
```

`ratio(7, 3)` returns 2. `ratio(7, 0)` reverts with empty data. Both parameters and the result use ABI `uint256`. Intermediates are mathematical integers subject to the rules for unsigned expressions. For example, `average(x, y) = (x + y) / 2` can average two maximum words. A negative difference or an unrepresentable final result fails.

## Build the library

```sh
src=examples/libraries/PoolMath.hence
hence explain "$src" --engine library
hence build "$src" .work/PoolMath --engine library
hence verify "$src" .work/PoolMath --engine library
```

The [parser](../../Hence/DSL/BinarySource.lean) receives the exact source bytes. A change to whitespace also requires a new certificate. This profile accepts ASCII files up to 4096 bytes with pure methods of two distinct `UInt` parameters. Expressions can use decimal literals, parameters, parentheses and `+ - * /`. Comments and Lean commands are rejected. The [formula compiler](../../Hence/IR/Formula.lean) supports a subset of these expressions and images up to 255 bytes.

* `creation.hex`, `runtime.hex` and `abi.json` describe a standalone contract. [LibraryABI.Certified](../../Hence/Proof/LibraryABI.lean) covers deployment, every method, unknown selectors, short inputs, payment refusal and insufficient gas. Complete calls can include trailing data.
* `inline-NAME.hex` is an EVM fragment. It consumes two arguments from the stack in declaration order. A plain fragment leaves one word. A checked fragment also leaves an error flag on top. A nonzero flag invalidates the value. The calling contract must justify available stack space and error handling.
* `meter.json` gives deployment and frame gas, fragment gas and peak stack usage. Frame gas excludes transaction costs. A library row with `revertFrame: 0` has no arithmetic failure path. Invalid ABI calls can still fail.

## Two clients of the same formula

```sh
src=examples/libraries/PoolMath.hence
for action in build verify
do
  hence "$action" "$src" .work/Ratio --engine placement --method ratio \
    --peer-package .work/PoolMath --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
done
```

Each client exports only `ratio`. The inline client computes it locally. The linked client checks the request and forwards exactly 68 bytes via `STATICCALL`. The other three library selectors revert at both clients. The package contains all three creation and runtime images. The two clients share `abi.json`. The full library exports `library-abi.json`.

[Paired.agree](../../Hence/Proof/LibraryPlacement.lean) proves both executions implement the same mathematical result, including an empty revert on arithmetic failure. This comparison requires a decoded request, the certified images at ordinary addresses, enough frame gas for each implementation, room for a child frame and enough gas after EVM forwarding. The `direct` and `linked` fields also specify execution when a request is invalid or resources are insufficient.

| Observation | Inline | Linked |
|---|---|---|
| Persistent state after the call | Unchanged | Unchanged |
| Child frames on a funded, decoded call | None | One static call, even on division by zero |
| Access list after success | Unchanged | Library warm |
| Access list after revert | Restored | Restored |
| Frame gas for a successful `ratio` with the default library | 88 | 2,847 cold or 347 warm |

Host prices are in `meter.json`. The linked success and arithmetic failure prices assume a cold target. A zero linked failure price means arithmetic cannot fail. Malformed input has a separate cost because the linked client rejects it before calling the library. `library-meter.json` separately prices the shared deployment and each library method.

### Selecting deployment assumptions

* `--sender` and `--nonce` (default 0) derive three consecutive CREATE addresses in `plan.json`. [Delivery.program](../../Hence/Proof/LibraryCreate.lean) checks creation of the library, inline client and linked client in that order. It assumes vacant addresses, valid creation transactions and sufficient deployment gas. The environment handles sender fees and nonce updates. [Lifetime](../../Hence/Proof/LibraryHistory.lean) covers finite sequences of frames at those addresses, including failed calls and insufficient gas.
* For an installed library use `--at 0x5fbdb2315678afecb367f032d93f642f64180aa3` instead of `--sender`, and choose a fresh output directory. The linked proof requires exactly `library-runtime.hex` at the target on each call. Hence does not query the chain or transmit transactions.

Repeat the method, deployment options and `--peer-package` at verification. Omitting `--peer-package` in both commands builds the default library from the same source. With a pin, the verifier reconstructs the approved library from source, matches the package and checks the two ABIs against Lean. It rejects a different implementation with the same signature. Both profiles regenerate proofs privately. Neither executes Lean text from supplied packages. Both use strict kernel replay. The [statement inventory](../../trusted/README.md#statement-and-abi-review) distinguishes the installed-address and deployment claims and their dispatch variants.

### One proof for both clients

What stops an implementation from rounding a price up? Even two implementations that agree on every output could make that mistake together. Check the rounding rule against the source first. This step needs no deployment or bytecode.

```sh
src=examples/libraries/PoolMath.hence
hence prove "$src" --property floor-quotient ratio --out .work/RatioRule.lean --engine alpha
hence prove "$src" --property between-inputs average --engine alpha
```

Each [law](../../Hence/DSL/Property/Binary.lean) covers all pairs of ABI words. A successful result `q` must fit in `uint256`. The source method leaves state unchanged and emits no events.

| Rule | Required outcome |
|---|---|
| `floor-quotient` | Revert on `y = 0`. Otherwise return `q` with `q * y ≤ x < (q + 1) * y`. |
| `between-inputs` | Always return `q` with `min(x, y) ≤ q ≤ max(x, y)`. This bounds the average without specifying how to round it. |

Now apply the saved rule to **both** clients in the package above.

```sh
hence prove "$src" --property floor-quotient ratio --out .work/RatioRule.lean --engine alpha \
  --check --package .work/Ratio --peer-package .work/PoolMath \
  --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
```

The [transfer theorem](../../Hence/Proof/LibraryProperty.lean) connects the same source claim to the returned bytes of both clients on decoded calls. Each client needs sufficient gas and its own installed code. The linked case additionally requires the verified library at the specified address and room for the child frame. You can reuse the source proof with another placement by changing the package and its deployment options.

`--check` compares the file byte for byte with a freshly generated proof. Replay checks the regenerated proof, source, two ABIs, library and host images together. A mismatch stops the check. Failure to find a proof by itself says nothing about whether the law holds.

### Reproduce the checks

Run the following from the checkout. The live test needs only the pinned Anvil binary from the [benchmark tools](../../bench/toolchain.py).

```sh
python3 -B bench/toolchain.py --only anvil
python3 -B scripts/test_placement.py --wide --anvil
```

The test builds two unrelated libraries, checks both deployment modes, transfers source laws to both clients and rejects incorrect laws, changed source, stale certificates, altered ABIs and substituted dependencies.

The [Anvil comparison](../../bench/placement.py) deploys PoolMath and the two `ratio` clients. It checks return data, reverts, gas and child traces for the inline client and for cold and warm calls to the linked client. It repeats each transaction one gas unit below its measured cost. On both runs, the only permitted ledger changes are the sender nonce increment and the exact fee balance changes for the sender and block beneficiary.

## Selection of method

The default [branch layout](../../Hence/Proof/LibraryBranch.lean) separates one total formula when possible. For compatible groups of four methods, the [computed dispatcher](../../Hence/Proof/LibraryHash.lean) derives a block offset and checks the whole selector. Other supported sets use a sequential dispatcher. The older linear proof format is accepted only after exact reconstruction. The verifier replays the current proof against the same bytes, ABI and prices.

The [recorded placement benchmark](../../bench/results/placement.tsv) uses an earlier dispatcher with a different frame price for `ratio`. Reproduce it separately to keep comparisons on the same library bytes.

```sh
python3 scripts/place.py examples/libraries/PoolMath.hence --method ratio \
  --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266 --output .work/RatioFast --controls
python3 bench/placement.py .work/RatioFast --check bench/results/placement.tsv
```
