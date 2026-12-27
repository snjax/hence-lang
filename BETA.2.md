# Hence 0.1.0-beta.2

27 December 2026 · [Download the Linux x86-64 CLI and checksum](https://github.com/snjax/hence-lang/releases/tag/v0.1.0-beta.2) · [Installation](docs/index.md) · [Previous release](BETA.1.md)

The compiler produces a smaller verified 3pool package with the same
integer rounding rules. You can also recover a specification for an existing
contract from its bytes and prove properties of a specification before
compiling it. Each result has a different scope. A draft from the importer
still needs review and verification against the supplied bytes.

This is an experimental release for local use. Read the [trust assumptions](docs/trust.md)
and [limits](docs/limits.md). Lean can rely on native computations and on
answers from Z3 and cvc5. A proof concerns the stated specification, environment
and dependencies. There has been no independent audit.

This prerelease uses the recorded unseen projects and the two rehearsal
projects. The release decision accepts the absence of a fresh independent
round with a new author.

## Changes

* **Language and CLI.** A relation needs at least one scalar key. Fixed
  lengths must be in the range 1 to 65,536. The reader diagnoses unused
  curve bindings and fields called like functions. Upgrade reports identify
  the prior deployment. The offline CLI includes the bytecode importer.
  See the [language reference](docs/reference/index.md), [diagnostics](docs/messages.md)
  and [commands](docs/cli.md).
* **Compiler.** Shared blocks include matching exits and revert paths.
  Packing carries the widths of the fields through reads and arithmetic.
  Searches for a stack layout and a price can run in a worker thread
  without forking that thread. The verifier checks the selected creation
  and runtime bytes.
* **Exact choices.** A trial value is useful only if two exact inequalities
  certify the boundary. A miss runs the general search on chain. At build
  time, an open loop proof can trigger a second compilation without trial
  rounds. Later attempts with a different storage layout keep that search
  if it compiled. Each new image starts a fresh verification. A counterexample, a
  short run or a request for a subset of the paths cannot trigger that
  retry. See [the gas guide](docs/little-gas.md#when-the-price-is-a-root).
* **Existing code.** WETH9 built with Solidity 0.4.19 was recovered from
  ABI, creation and runtime. Its payable fallback accepts unknown selectors.
  The generated specification verified against the unchanged bytes and
  the replay matched on 636 calls. The tests distinguish `receive any()`
  from a receive method restricted to empty calldata.
* **Protocol properties.** [FeeTransfer](tests/core/theorems/ordinary/FeeTransfer.hence)
  leaves the total implicit and pays a collector. [CoreCalls](tests/CoreCalls.lean)
  proves supply conservation with `auto_hence` even when the accounts
  coincide. An extra credit in a second specification refutes conservation
  in one call. [CoreWithin](tests/CoreWithin.lean) checks two sufficient
  seriality conditions and expects the unrestricted epoch claim to fail.
  These are proofs about the specification, independent of bytecode.
  See [the theorem guide](docs/checking/theorems.md).

## Import coverage

On the withdrawal fixture [Purse](docs/existing-code.md), 45 of 47 drafts
are complete and 35 verify against the original bytecode. The successful
proofs cover 27 legacy solc builds and eight Vyper builds. Two Vyper 0.3.7
builds still have incomplete drafts. They are negative controls for the
[source comparison](scripts/compiled_corpus.py). A proof of the source's
intended behavior on either image would be a regression. The ten solc
via-IR builds have a different issue. An
allocation check can produce `Panic(65)` for an extremely long reply
permitted by the foreign-call model. The generated draft specifies a
different error. [CoreLength](tests/CoreLength.lean) records the boundary.
This condition remains open. These counts describe one fixture.

```sh unrun
python3 -B scripts/test_core_import.py --all --prove Purse/ --jobs 4
```

## 3pool measurements

The verifier accepted creation and runtime for [ThreePool](examples/core/ThreePool.hence)
with [Token](examples/fixed/Token.hence) for each coin and [CurveLP](examples/core/CurveLP.hence)
for the LP token. This certificate assumes a 64-bit clock and these specific
dependencies. It does not cover the deployed DAI, USDC or USDT contracts.
The pool still uses exact choices. The release build uses separate slots
and the general root search (`--apart --no-estimates`).

| Build | Deploy | 30 successes | All 39 | Busy 100 | Runtime bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Hence beta.1 | 3,807,030 | 2,509,862 | 2,822,111 | 10,127,121 | 16,332 |
| Hence beta.2 | 2,299,171 | 2,315,957 | 2,614,363 | 8,921,065 | 9,874 |
| Solar gas/10000/tight | 1,697,372 | 1,759,730 | 2,015,172 | 6,987,372 | 7,361 |
| Hence packed experiment, unverified | 2,154,015 | 1,925,025 | 2,187,498 | 7,418,457 | 9,498 |

The 39 calls include 30 successes and nine expected reverts. The busy
history starts from a fresh pool. Relative to beta.1, deployment costs
39.6% less, the 39 calls cost 7.4% less and the busy history costs 11.9%
less. Solar still saves gas on both histories. The packed candidate from
`f7865328d` matched the observed results on both histories but lacks a full
proof. Alpha.3 differs in rounding, so its gas figures are excluded.

There is one tradeoff in the [compiler comparison](scripts/core_prices.py).
With a separate slot per field and no clock limit, sharing code cuts the
runtime from 10,231 to 9,059 bytes compared with disabling outlining.
The upper bound for `stop_ramp_A()` rises from 92,678 to 99,015 gas (+6.8%).
The release build has a 64-bit clock. Its bound is 98,621 and the largest
measured frame for that method used 23,921 gas.

The [regression check](docs/gas.md#3pool-regression-check) binds receipts
to the actual verified packages, checks the histories and all four
[budgets](bench/core/pool-gas.json) and compares each frame with its gas bound.
The release pool's runtime SHA-256 is
`1f09601fa6717033641af2a5b4412956867782d2e29a7d8dc925fed1e1177149`.

```sh unrun
python3 -B bench/core_packages.py --build pool --check-gas --table
```

## Root search

[TwoLevels](tests/core/small/TwoLevels.hence) asks for the floor and ceiling
of one fourth-degree root. The compiler can share a search between a
strict and a non-strict comparison. If a product is strictly greater
than a natural number, its subtracted factor must be positive. This lets
the [prover](Hence/Core/Tactic/Slope.lean) use a non-strict subtraction
guard for both. Two fully verified images illustrate the effect. With the
general search the runtime was 1,438 bytes and the gas bound was 56,566.
With adjacent checks they fell to 1,004 bytes and 40,977 gas.

[Uneven](tests/core/small/Uneven.hence) originally exceeded the 300-second
suite limit. The general search verified at 1,555 runtime bytes and an
86,021 gas bound. Adjacent checks with a single-word common factor verified
at 1,426 bytes and 81,735 gas. All 17 expected refusal labels matched.
Biasing the estimate for small products added 15 bytes and raised the
bound by 135 gas. The compiler now reserves that adjustment for multiword
products. The exact tests still decide whether the estimate is usable.

## Reproduction

The small-contract suite ran in three parts during release preparation. All 353 positive
cases verified and all 80 expected refusals matched. The suite excludes
12 cases marked open. The release workflow reruns these cases on the
tagged source. For Exchange in the slice milestone, the general root search
and separate storage slots also give a complete proof without limiting
the block time.

The installed CLI passed the offline test, including an edited contract,
an altered package, a Lean theorem, a counterexample and two linked
contracts. The fast milestone run (`untrusted/core_suite.py --first`)
verified 14 contracts. It omits the four long contracts and the negative
controls. See [the full suite definitions](BETA.md#release-gates) and
[workflow results](https://github.com/snjax/hence-lang/actions/workflows/beta.yml)
for their separate checks.

The [documentation checks](scripts/test_core_docs.py) compile examples,
compare expected diagnostics and verify the examples marked for proof.
Use `python3 -B scripts/test_core_docs.py --prove` to include the proof
and shell examples. For a packaged installation, `npm test -- --packed`
exercises the archive outside the source tree with system Python disabled.
