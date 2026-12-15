# Straight-line paths

Run `python3 scripts/segments.py` to regenerate the checked-in Token move and
approval fragments, V1 quotes and the reusable opcode proofs in
[Region.Steps](../FormalEVM/IR/Region/Steps.lean). Use `--check` to compare without writing. The CLI accepts a
custom JSON specification. For example, save the following as `.work/demo.json`.

```json
{
  "runtime": "../backend/token.runtime.hex",
  "namespace": "FormalEVM.Token.Example",
  "imports": ["FormalEVM.Token.Address", "FormalEVM.Proof.Blocks"],
  "fragments": [
    ["checkCaller", 517, 522, "dst", []],
    ["prepare", 527, 556, "dst", []]
  ]
}
```

```sh
lake build FormalEVM.Token.Address FormalEVM.Proof.Blocks
python3 scripts/segments.py --spec .work/demo.json --output .work/demo.lean
lake env lean .work/demo.lean
```

The runtime path is relative to the JSON file. Each fragment supplies a theorem
name, inclusive entry PC, exclusive end PC, a space-separated stack (top first)
and memory as whole 32-byte words (low offsets first). Alphabetic identifiers
become parameters and decimal literals are concrete. Use `["*"]` for arbitrary
untouched memory. End the fragment after a jump, before effects that change
storage or before a terminal instruction. Generate alternatives for different
memory sizes at the same PC when expansion gas varies.

Import `FormalEVM.Proof.Blocks` and the contract module defining `code : Bytes`
and `destinations : jumpdests code = ...` for jumps. Use a namespace nested in
`FormalEVM` where these are in scope. The Python API is `render(namespace,
fragments, code=bytes_value, imports=modules)`. The default emits direct EVM
expressions for calldata and hashes. The built-in Token entries use the
definitionally equivalent `arg` and `mapSlot` abbreviations.

The untrusted generator computes concrete PCs, stack expressions, memory
updates and gas, and emits a `Storage.Plain` theorem. Lean checks each step
against the imported bytecode. Regeneration by itself proves nothing. Compose
the checked theorem with other paths using `Storage.join` and the terminal
rules in `FormalEVM.Proof.Segments`. See `FormalEVM/Token/Approve.lean` for the
separate obligations at writes, branch exits, logs and return.

For the Stable profile an initial memory list beginning with `"scratch"` contains the
machine's allocated words in ascending address order after this marker. Import
`FormalEVM.Stable.Scratch` and `FormalEVM.Proof.Memory` and open the Stable namespace.
An aligned MSTORE can skip unallocated words. Their bytes are zero and the path
includes the quadratic memory expansion cost. An aligned MLOAD from this memory
reuses the symbolic word and requires a proof that it fits in 256 bits. Use
`["*"]` to describe an arbitrary byte buffer with a minimum length instead.

## Linked paths

Use an optional `"labels": "../backend/market.json"` next to `runtime` for
linker-relative specifications. Both files are relative to the specification.
The linker supplies a JSON object mapping labels to instruction boundaries.
With labels enabled, replace the two numbers in every fragment with a pair
of label names, or a start label followed by a run number.

```json
[
  ["amount", "reserve", "query", "r reply"],
  ["addLimit", "addPriced", "addPriced.checked", "tokens minted shares", ["*"]],
  ["addFits", "addPriced.checked", {"run": 0}, "tokens minted shares", ["*"]]
]
```

The first two rows span half-open ranges. The last selects the first nonempty
straight-line run before the next label. Runs include a closing JUMP or JUMPI.
Instructions handled by separate proofs, such as SLOAD, LOG and CALL, split
the runs and are excluded. For MSTORE the preceding literal offset, if any,
also belongs to the memory proof. The scanner skips PUSH payloads.

A label pair is useful for a variable-length guard, including one reduced to
JUMPDEST. Run numbers depend on the placement of branches, effects and labels.
If that structure changes, revisit the selected runs and initial stacks. Lean
rechecks the generated local steps. Composing them into a full method still
requires checking that its entry points and continuations agree.

```sh
python3 scripts/test_market_segments.py
python3 scripts/test_market_segments.py --linked
```

The first command checks byte-for-byte reproduction of the Market paths and
Exchange query paths. The second also recompiles changed LP guards from DSL
and a variant with no post-quote limits. It regenerates all local paths and
replays the two guard paths, their successors and a later route in Lean.

For `native_region=True`, import `FormalEVM.IR.Region.Steps` together with the
usual dispatch and storage lemmas. Lean checks each reusable stack transformer
against `Storage.step` at arbitrary program counters, with arbitrary memory,
state and stack tail. A generated certificate supplies the opcode and PUSH data
from the actual image, and checks gas, stack bounds and branch targets at each
use. Memory operations and jumps retain their specific proof obligations.

For repeated ABI paths the generator first looks up the opcode sequence
(including PUSH widths) in `scripts/read_blocks.py`. A hit reuses a Lean
theorem parameterized by the PC, immediates, snapshot and stack tail. Each
use must still establish the bytes, jump destination and remaining stack
space. A miss emits individual `ReadPath` steps. To refresh the shared
theorems run `python3 -B scripts/read_blocks.py`. The replay test checks the
generated module byte for byte and uses both modes on the same image.
