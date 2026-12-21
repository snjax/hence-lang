# Trusted components of the alpha

Start with the [trust assumptions](../docs/trust.md). The [module list](modules.json) defines the audit scope. Lean derives the [statement dependencies](roots.txt) using the [closure template](AlphaClosure.lean.in). Run `python3 -B scripts/check_alpha_closure.py` from the repository root to check the list.

The [unpacked release](../docs/alpha.md) separates execution semantics in `execution/`, specifications in `specification/`, statements and dependencies in `statements/` and `definitions/`, verification in `verification/` and optional trust modes in `optional/`. The Git checkout keeps each source in one place, including the [EVM model](../Hence/EVM/Machine.lean) and [verifier](../scripts/verify.py).

## Stable deployments in the beta

The verifier audits [Stable statement dependencies](stable-roots.txt)
for full-source Stable projects with a CREATE sequence. The
[probe](StableClosure.lean.in) starts from 18 checked theorem types and
the ABI exporter for all three contract types. It follows definitions and
inductive constructors, omitting proof terms and Lean's own libraries.
The [checker](../scripts/stable_closure.py) rejects added or missing modules
and discrepancies with the audited theorem names.

`Hence.*` denotes repository modules. `StableLink.*` and `FixedStableB.*`
denote modules regenerated in a private verifier workspace. Inspect their
construction in [stable_proof.py](../scripts/stable_proof.py),
[stable_views.py](../scripts/stable_views.py),
[fixed_supply.py](../backend/fixed_supply.py) and
[pool_project.py](../scripts/pool_project.py). The module list is a review
boundary. Changes inside an existing module still need semantic review.
