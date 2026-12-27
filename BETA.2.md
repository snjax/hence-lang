# Hence beta.2 engineering notes

Work in progress, 27 December 2026. The starting tree is `455ec36fe`. The
[previous beta](BETA.1.md) is still the release reference. No beta.2 tag,
package or deployment has been published from this worktree.

## What to check

* **Compiler.** Shared blocks include matching exits and revert paths.
  Packing carries the widths of the fields through reads and arithmetic.
  Searches for a stack layout and a price can run in a worker thread
  without forking that thread. The package still needs a proof for the
  selected creation and runtime bytes.
* **Exact choices.** A trial value is useful only if two exact inequalities
  certify the boundary. A miss runs the general search on chain. At build
  time, an open loop proof can trigger a second compilation without trial
  rounds. A new image starts a fresh verification. A counterexample, a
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
The release must keep this condition open until the specification or
the model accounts for it. These counts describe one fixture.

```sh unrun
python3 -B scripts/test_core_import.py --all --prove Purse/ --jobs 4
```

## 3pool measurements

The histories contain 39 calls (30 successes and nine refusals) and
100 successful calls. The fee, rounding and exact choices in the
[pool specification](examples/core/ThreePool.hence) are unchanged.
The compiler experiments use the same 64-bit clock assumption.
Deployment is separate. The successful calls column is part of the
39-call total.

| Build | Deploy | 30 successes | All 39 | Busy 100 | Runtime bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Starting budgets](bench/core/pool-gas.json) | 2,750,838 | 2,407,015 | 2,712,609 | 9,576,883 | — |
| Separate slots, experimental | 2,046,195 | 2,251,729 | 2,536,608 | 8,650,041 | 8,697 |
| Packed, experimental | 2,154,015 | 1,925,025 | 2,187,498 | 7,418,457 | 9,498 |
| Solar gas/10000/tight | 1,697,372 | 1,759,730 | 2,015,172 | 6,987,372 | 7,361 |

The table uses `c33dc2578`. Repeating both histories at `f7865328d` gave
identical results and gas costs for each Hence layout. On each history
Solar and both layouts agree on call tags, outcomes, return data, logs and the state recorded
by the harness. The packed candidate saves 19.4% on the 39 calls, 22.5%
on the busy history and 21.7% at deployment against the starting budgets.
Solar is still cheaper on both histories. Alpha.3 has different outcomes
on seven calls, so it cannot serve as an equivalent baseline.

```sh unrun
for series in pool pool-busy
do
  python3 -B bench/core_gas.py "$series" packed=tree:.,packing=true,clock=64 plain=tree:.,clock=64 best=references --jobs 5 --out ".work/$series.json"
done
```

These commands benchmark candidates. Only the following check on a verified
package can qualify a build for the release table. It checks both histories
and separate budgets for deployment, successes, all calls and busy calls.
The current milestone requests separate slots. A change of layout requires
measuring the package that the verifier actually accepted.

```sh unrun
python3 -B bench/core_packages.py --build pool --check-gas --table
```

## Verification status

Both dependencies of ThreePool, Token and CurveLP, verified. The pool still
needs a complete certificate. In one separate-slot build the Lean simplifier
exhausted its budget at loop entry 4.27 of `add_liquidity`. In the packed
candidate the isolated check for this path completed in 3.15 seconds
(52,686 heartbeats). A filtered run leaves all other paths open.
The smaller [Exchange](examples/core/Exchange.hence) also has an open
loop entry in the first build. A second build using the general search
is pending.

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

The three runs of `python3 -B untrusted/core_small.py --part K/3 --jobs 5`
used K = 1, 2 and 3. All 353 positive cases verified and all 80 expected
refusals matched. The suite excludes 12 cases marked open. It started at
`c33dc2578`. The local run picked up the change to single-word estimates
before it reached StablePerShare and Uneven. A separate run using the
code in `f7865328d` verified all four affected examples (TwoLevels,
LevelOfThree, StablePerShare and Uneven) and checked their refusal
labels. `lake env lean tests/CoreSearch.lean` passed.

The native build completed 399 targets. The guide checks processed
171 examples, with 132 compilations and 31 expected refusals. The site
build produced 41 pages. At `4b02c3a33`, the documentation proof run
checked the expected results of 83 marked examples and nine groups
of shell commands across three machines. Repeat it on the release commit
before publishing.
