# Trusted components of the alpha

Start with the [trust assumptions](../docs/trust.md). The [module list](modules.json) defines the audit scope. Lean derives the [statement dependencies](roots.txt) using the [closure template](AlphaClosure.lean.in). Run `python3 -B scripts/check_alpha_closure.py` from the repository root to check the list.

The [unpacked release](../docs/alpha.md) separates execution semantics in `execution/`, specifications in `specification/`, statements and dependencies in `statements/` and `definitions/`, verification in `verification/` and optional trust modes in `optional/`. The Git checkout keeps each source in one place, including the [EVM model](../Hence/EVM/Machine.lean) and [verifier](../scripts/verify.py).

## Pool deployments in the beta

For a full project with a CREATE sequence, the verifier checks a separate
inventory for each profile. The theorem names and exported contracts are
fixed in the verifier. A package supplies neither the probe nor its policy.

| Profile | Theorem roots | Statement modules |
| --- | ---: | ---: |
| V1 | [18](V1Closure.lean.in) | [113](v1-roots.txt) |
| Liquidity | [22](LiquidityClosure.lean.in) | [137](liquidity-roots.txt) |
| Stable | [18](StableClosure.lean.in) | [152](stable-roots.txt) |

The [shared traversal](PoolClosure.lean.in) starts at theorem types and
ABI exports for the pool and its tokens. It follows definitions and inductive
constructors, skipping proof bodies and Lean's own libraries. After kernel
replay the [checker](../scripts/pool_closure.py) rejects added or missing
modules and discrepancies with the audited theorem names. The check runs
during both `build` and `verify`.

`Hence.*` denotes repository modules. `PoolLink.*`, `StableLink.*` and
`FixedStableB.*` denote modules regenerated in a private verifier workspace.
Inspect their construction in [link_proof.py](../scripts/link_proof.py),
[stable_proof.py](../scripts/stable_proof.py),
[stable_views.py](../scripts/stable_views.py),
[fixed_supply.py](../backend/fixed_supply.py) and
[pool_project.py](../scripts/pool_project.py). The module list is a review
boundary. Changes inside an existing module still need semantic review.
