# Routing 34 Exchange and 38 3pool selectors

The measured prefix starts at PC 0 and stops immediately before the chosen
handler's JUMPDEST or the shared revert arm. No protocol method bodies are
included. Every comparison uses the same marker routines and the same ABI
ordering. The baselines use one full selector comparison per branch.

| ABI | Scheme | Bytes | Mean hit | Worst hit | Worst unknown | Empty |
|---|---|---:|---:|---:|---:|---:|
| Exchange | Linear | 388 | 396.00 | 759 | 777 | 777 |
| Exchange | Selector % 31 | 563 | 73.41 | 109 | 139 | 117 |
| 3pool | Linear | 426 | 440.00 | 847 | 847 | 847 |
| 3pool | Low 5 bits | 595 | 74.58 | 129 | 140 | 96 |
| 3pool | Selector % 30 | 603 | 76.00 | 109 | 120 | 76 |

The default score is the sum of successful dispatch costs with one call per
selector. Relative to linear search, the chosen prefixes cost 175 and 169
extra runtime bytes. The 3pool modulo-30 alternative saves 20 gas on the
worst hit at a cost of 8 more bytes and 1.42 gas on the mean. See
[summary.tsv](summary.tsv) and [methods.tsv](methods.tsv) for the full
measured comparison, including the full selector, entry PC and individual gas
charge. The optimizer considers high five bits, low five bits and residues
modulo 1 through 32. Only the two default layouts have concrete Lean proof
modules here.

## Reproduce

From the repository root with the benchmark toolchain installed, run

```sh
python3 -B backend/bucket.py --check
lake build FormalEVM.Examples.ExchangeRouter FormalEVM.Examples.ThreePoolRouter
lake env lean tests/Bucket.lean
lake env leanchecker -v FormalEVM.IR.BucketHead FormalEVM.IR.Bucket FormalEVM.IR.BucketResult FormalEVM.Examples.ExchangeRouter FormalEVM.Examples.ThreePoolRouter
python3 -B bench/bucket_router.py --check
```

The source lists come from [the exchange ABI](../../../experiment/uniswap/upstream/uniswap_exchange.json)
and [the 3pool ABI](../../../experiment/curve/abi.json), joined by signature
to the [historical tables](../history/README.md). Lean recomputes each method
ID from the emitted signature, and Anvil independently recomputes Keccak.
Lean checks the supplied list. The join with the historical ABI files is
checked separately by the Python command.

Anvil 1.4.4+05794498 runs Cancun with the code installed at a local test
address. This measures runtime dispatch only. There is no deployment
comparison. From each receipt we subtract transaction intrinsic gas and
the marker's 17 gas or the empty revert's 5 gas (4 for linear). Markers
return the one-based ABI ordinal as a word, or 255 for the fallback. The
test checks output and status on all methods, one unknown selector per
reachable index, lengths 1 to 3, and empty input with and without ETH.
For table layouts every method is also called with a suffix and 1 wei.
Failures revert with no data. The historical V1 default entry is represented
by an **empty-only** fallback. This deliberately differs from handling every
unmatched selector in the default entry. All nonempty unknown and short
inputs revert in this profile. 3pool has no fallback.

## Link and verify a continuation

1. Use `backend/bucket.py` with `link({selector: body}, fallback)` to prefix
   every supplied byte string with a JUMPDEST and choose a layout. The
   caller supplies termination and any internal relocations. The optional
   integer `weights` reorder comparisons within buckets. The `metric`
   argument selects total matched gas, worst hit, size or worst miss.
   For an external assembler use `prefix({selector: absolute_pc}, fallback_pc, mode)`
   with the same key order and mode in every pass. The branch table holds
   four-byte-aligned addresses divided by four. All branch starts fit in
   1024 bytes and handler addresses use PUSH2.
2. Pass the full final image to `lean(name, signatures, image)`. Reprove
   `wired` and `checked` over the new bytes. The checker requires distinct
   selectors, distinct output PCs, full selector comparisons in every
   collision chain and valid jump destinations computed over the whole
   image. The last selector byte must be nonzero to exclude right-padded
   short calldata. The test file changes table entries, comparison bytes,
   destinations and instruction boundaries, and also checks that changing
   only a continuation can leave dispatch valid.
3. Use `IR.Bucket.enter` at the handler PC with stack `[tag]` and empty
   memory. `IR.Bucket.selected` and `unique` cover all collisions,
   `short` covers every input shorter than four bytes, `empty` covers
   enabled empty dispatch, and `denied` settles missed calls with arbitrary
   initial gas. Compose further steps with `EVM.Path.trans` or lift via
   `EVM.Storage.Path.ofPure`. The supplied cost excludes the destination
   instruction. The header costs 40 gas (42 for modulo), a nonempty group
   adds 1 gas plus 22 per selector tested, and a miss in that group adds
   11 gas to return to the rejection path. Exchange spends 19 more gas
   on the empty-calldata decision.
4. Full method proofs must bind the canonical signatures to the approved
   DSL methods, check payability, argument length and argument encoding,
   then establish the body, external interactions, result, rollback and gas
   behavior. These first-stage examples intentionally let four-byte matches
   reach markers before any such checks.
