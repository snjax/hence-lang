# Trusted components of the alpha

Start with the [trust assumptions](../docs/trust.md). The [module list](modules.json) defines the audit scope. Lean derives the [statement dependencies](roots.txt) using the [closure template](AlphaClosure.lean.in). Run `python3 -B scripts/check_alpha_closure.py` from the repository root to check the list.

The [unpacked release](../docs/alpha.md) separates execution semantics in `execution/`, specifications in `specification/`, statements and dependencies in `statements/` and `definitions/`, verification in `verification/` and optional trust modes in `optional/`. The Git checkout keeps each source in one place, including the [EVM model](../Hence/EVM/Machine.lean) and [verifier](../scripts/verify.py).
