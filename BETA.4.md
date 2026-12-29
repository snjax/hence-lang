# Hence 0.1.0-beta.4

29 December 2026 · [Linux x86-64 CLI and checksum](https://github.com/snjax/hence-lang/releases/tag/v0.1.0-beta.4) · [Install Hence](docs/index.md) · [Previous release](BETA.3.md)

The compiler now stores the six reserve and fee balances of [3pool](examples/core/ThreePool.hence) in two words. The specification, rounding and accepted inputs are unchanged. The same certificate covers the storage layout, creation and all 37 pool methods.

## What changed

* [One table can use several widths](docs/reference/state.md#where-the-values-are-stored). The invariant allows DAI balances up to `10^30` and USDC and USDT balances up to `10^18`. Two 128-bit fields hold the DAI pair. Four 64-bit fields hold the other two pairs. The code uses direct slots without hashing these keys.
* The compiler can also place bounded tables with several keys in consecutive slots alongside hashed tables. The [layout checker](design/CoreHints.md#widths-per-key) checks coverage, disjointness and bounds. The bytecode proof checks indexed reads and the effect of updates on neighbouring fields.
* The optimizer shares code for dynamic access. The IR interpreter can now carry a missing return word into an internal length check. Trying to use that word in arithmetic or an external return still fails.

## Verified gas

| 3pool | Beta.3 | Beta.4 | Reduction |
| --- | ---: | ---: | ---: |
| Runtime bytes | 9,156 | 9,133 | 0.3% |
| Deployment gas | 2,082,496 | 2,077,859 | 0.2% |
| 30 successful calls | 1,834,007 | 1,778,503 | 3.0% |
| 39 calls including nine reverts | 2,087,558 | 2,029,077 | 2.8% |
| 100 calls on a fresh pool | 7,088,486 | 6,921,116 | 2.4% |

The 100 calls cost 6,987,372 gas with the best tested Solar settings, 7,094,343 with solc and 7,247,956 with Lithe. Hence saves 0.9% against Solar on that history. It costs 1.1% more on the 30 successful calls and 38.3% more to deploy. The [comparison](docs/gas.md) includes the differences in input ranges and the largest losses on individual calls.

## Reproduce the results

Use the [candidate procedure](BETA.md#run-a-candidate-on-local-machines) and the [benchmark dependencies](docs/gas.md#what-is-compared). The placement tests include six changes to the hints with both bytecode images held fixed.

```sh unrun
python3 -B scripts/core_native.py
python3 -B scripts/test_core_lanes.py
python3 -B bench/core_packages.py --build pool --check-gas --table
```

The runtime SHA-256 of the pool template is `16674229737ba6293f5d3a3fbd28734917ad835992fdd3782c3cba38d9aa0f7b`. The constructor fills the immutable fields. The [gas budgets](bench/core/pool-gas.json) keep the two replay histories fixed.

## Scope

The compiler tries per-key packing for mutable tables with a single enumeration of two to four keys. It skips upgrades. Do not switch an existing proxy to this image. Moving the balances requires a separate [migration proof](docs/reference/upgrades.md).

This is an experimental prerelease for local use. The proof covers creation and all 37 pool methods with the example [Token](examples/fixed/Token.hence) and [CurveLP](examples/core/CurveLP.hence) packages. Equivalence to a historical deployment and compatibility with real coins remain outside the claim. Native Lean computations and answers from Z3 and cvc5 can enter the [trusted base](docs/trust.md). Review the [limits](docs/limits.md) before use.

This release uses the recorded unseen projects and the two rehearsal projects. The release decision accepts the absence of a new independent author round. There has been no independent audit.
