# Hence 0.1.0-beta.3

28 December 2026 · [Linux x86-64 CLI and checksum](https://github.com/snjax/hence-lang/releases/tag/v0.1.0-beta.3) · [Install Hence](docs/index.md) · [Previous release](BETA.2.md)

The same [3pool specification](examples/core/ThreePool.hence) now costs 20.5% less gas on a history of 100 calls. The verifier checks the exact integer rounding rules over the full EVM timestamp range. Beta.2 needed a 64-bit clock for this proof.

## What changed

* A zero transfer in the [example token](examples/fixed/Token.hence) emits the required event and skips all storage access. Gas falls from 27,911 to 23,479. A history of 47 calls with positive transfers costs 299 gas more than in beta.2.
* The compiler can carry an already loaded storage word into a shared function. It also combines writes, shares wide arithmetic and drops unused results. The [optimizer studies](bench/studies/README.md) isolate these effects and record the settings that made some calls more expensive.
* A timestamp can share a word with another field. A reserved value redirects the read to a separate word for large timestamps. The compiler clears that word when the value fits again. The verifier checks both representations. One large `ramp_A` costs 12,415 gas more than with separate slots.
* The constructor can keep both words of a 257-bit deadline. If an event requires a result that cannot fit its declared ABI type, the call still reverts. The [gas guide](docs/gas.md#3pool-regression-check) names the two affected methods.

## Verified gas

| 3pool | Beta.2 | Beta.3 | Reduction |
| --- | ---: | ---: | ---: |
| Runtime bytes | 9,874 | 9,156 | 7.3% |
| Deployment gas | 2,299,171 | 2,082,496 | 9.4% |
| 30 successful calls | 2,315,957 | 1,834,007 | 20.8% |
| 39 calls including nine reverts | 2,614,363 | 2,087,558 | 20.2% |
| 100 calls on a fresh pool | 8,921,065 | 7,088,486 | 20.5% |

The last history costs 6,987,372 gas with the best Solar settings, 7,094,343 with solc and 7,247,956 with Lithe. The cheapest Solar deployment costs 1,501,966 gas. Hence costs 38.7% more to deploy and 1.4% more on the last history. The [full comparison](docs/gas.md) includes the other contracts, individual tradeoffs and differences in the accepted inputs.

## Reproduce the results

The release checks use the [local candidate procedure](BETA.md#run-a-candidate-on-local-machines). With the [benchmark dependencies](docs/gas.md#what-is-compared) installed, rebuild the verified pool and check its gas budgets from the repository root.

```sh unrun
python3 -B scripts/core_native.py
python3 -B bench/core_packages.py --build pool --check-gas --table
python3 -B bench/studies/deadlines.py
```

The runtime SHA-256 of the measured pool is `b019c7958ae19044545fed063ceba4782e66f132b8b63dabfc54f3387f20ecef`. The [regression budgets](bench/core/pool-gas.json) bind the creation bytes and call histories. A different layout can change both the deployment and runtime code. Existing deployments need a checked [migration](docs/reference/upgrades.md) before switching layouts.

## Scope

This is an experimental prerelease for local use. The proof covers creation and all 37 pool methods with the example [Token](examples/fixed/Token.hence) and [CurveLP](examples/core/CurveLP.hence) packages. Equivalence to a historical deployment and compatibility with real coins remain outside the claim. Native Lean computations and answers from Z3 and cvc5 can enter the [trusted base](docs/trust.md). Review the [limits](docs/limits.md) before use.

This release uses the recorded unseen projects and the two rehearsal projects. The release decision accepts the absence of a new independent author round. There has been no independent audit.
