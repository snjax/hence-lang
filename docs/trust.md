# Trust assumptions and audit scope

In the two release examples, the target statement links the approved source, ABI, creation code and runtime to the Lean semantics. For `Claim`, read `certify` in [verify_auto.py](../scripts/verify_auto.py). For `Count`, inspect `obligations` in [fixed_views.py](../scripts/fixed_views.py) and `obligation` in [fixed_post.py](../scripts/fixed_post.py). Check the premises about initial state, environment and successful transitions.

[Bytecode conformance](conformance.md) describes the guarantees about calldata suffixes, storage and reentrancy for each profile.

For [state publication](reentrancy.md), inspect `obligations`, `prefix_certificate`, `local_pair` and `attach` in [publication.py](../scripts/publication.py), including the pinned runtime bytes for callees. Include `Coherent`, `Linked`, `Reenters`, `Direct.graph`, `WriteSet.Confined`, `WriteSet.PrefixConfined`, `Surface.StableReads`, `localOnly` and `Direct.clearOnly` when reviewing dependencies. The proof refers to the code listed in the catalog. The operator must ensure that the deployed network matches it.

For the default account book build of [Token.hence](../examples/fixed/Token.hence), review the [source interpretation](../Hence/DSL/Fixed/Source.lean), [literal byte selection](../scripts/fixed_source.py) and [delivery target](../scripts/fixed_pair_certificate.py). The checked `Bound` proposition fixes the parser result, endpoints, events and typed errors. Lean checks that the [specializer](../Hence/DSL/Fixed/BookSource.lean) produced the declared endpoints. Review the account book interpretation itself, since that definition assigns meaning to the accepted equations. The history theorem assumes distinct storage keys for the pairs in scope and coverage of the pairs accessed. With `--engine auto`, [indexed storage](conformance.md#indexed-storage) instead limits allocation to 2^95 − 2 distinct spenders over the lifetime of the token.

## Checking the theorem you requested

For the [103 profiles covered in Alpha.3](../trusted/README.md),
replay checks the exact theorem type, the module that supplied each claim
and two dependency lists. One list covers the statement and the other
covers the Lean code that emits the ABI. The verifier checks the actual
ABI against that output. An extra premise, a missing conjunct or a new
dependency stops verification.

For example, `hence prove Token.hence --conserves-supply` checks issuance
from the specification alone. Adding `--package DIR` also requires the
original delivery theorem, the linked supply property and the physical
storage guarantee. The statement about stored supply has no allowance-key
premises. A full history of the allowance table requires separated keys
and coverage. With `--requests CALLS.json --trust native` the extra
[`RequestedHistory` theorem](fixed.md#verifying-one-full-allowance-history)
proves both for that ordered sequence of direct calls. The verifier accepts
exactly one additional native fact to check the inferred keys. It still
requires the original package facts unchanged. Review each claim and its
premises even when no module has changed.

## Arithmetic boundary

The Auto parser accepts a closed source grammar. Fixed embeds contract definitions in Lean. Audit the [domain checker](../Hence/DSL/Fixed/Domain.lean), its explicit list of primitives, the [proof arguments](../Hence/DSL/UInt.lean) and the [replay checks](../Hence/DSL/Fixed/Declarations.lean). The checker walks helper bodies across imports and checks theorem dependencies against `propext`, `Quot.sound` and `Classical.choice`. It can reject a safe definition whose implementation it cannot inspect.

These rules cover built-in arithmetic and the declared contract roots. They cannot establish the intended economic meaning of a custom function. For example, a developer can explicitly return zero on insufficient funds. Review that policy in the specification. Lean files can run macros, elaborators and initialization code. Only load trusted Lean projects and compiled modules. The arithmetic checker provides no process isolation.

## Release directories

| Directory | Audit scope |
| --- | --- |
| `trusted/execution` | Instructions, gas, deployment, frame entry, return and revert for the Cancun subset |
| `trusted/specification` | DSL parsing and expansion, ABI, types, invariants, slots and postconditions |
| `trusted/statements` | Meaning of deployment, direct call and history claims |
| `trusted/definitions` | Other modules referenced by the selected definitions |
| `trusted/verification` | Input and byte selection, target construction, ABI comparison, Lean invocation and axiom checks |
| `trusted/optional` | Solver bridge for modes with additional assumptions |
| `untrusted` | Implementation and proof search, optimization, helpers, experiments, tests and packaging |

The Git checkout records the [module split](../trusted/modules.json) for the reference checks. For other profiles, review the [additional statement and ABI inventories](../trusted/README.md) and the code that constructs the request. The physical directory alone cannot identify the trust boundary for every profile. The archive contains whole files, including nearby proofs. Follow dependencies from the root declarations to identify the definitions that affect a claim.

```sh
python3 -B scripts/check_evm_closure.py
python3 -B scripts/count_evm.py --details
python3 -B scripts/check_alpha_closure.py --details
```

The [EVM check](../scripts/EVMClosure.lean) traverses dependencies of nine entry points and two predicates. The execution definitions take the `KECCAK256` hash as an argument and the ninth entry point is the deployed one. They account for 141 declarations and 694 nonempty lines. Including input validity brings the count to 143 declarations and 698 lines. These counts cover the selected EVM and World definitions. An audit must also consider DSL semantics, theorem statements, axiom checks and the tools used to run verification.

The [example audit](../trusted/AlphaClosure.lean.in) follows definition types and bodies, including constructors of inductive types, from the listed roots. It checks the [Hence module list](../trusted/roots.txt), skipping theorem bodies and non-Hence dependencies. A zero location indicates a generated declaration without source coordinates. Review the choice of roots, macro expansion and problem statement manually. The archive split includes the statement roots of the two reference examples and the source account book profile. For Exchange, ThreePool and other profiles, include their roots and inspect the assumptions about external contracts.

For [full V1, Liquidity and Stable deployments](../trusted/README.md)
with a CREATE sequence, both `build` and `verify` compare the dependencies
of theorem statements and ABI exports against a module list for each profile.
The replay count covers the generated Lean libraries. The dependency count
also includes definitions in the host library and excludes proof bodies.
These counts measure different things.

## Trust modes

The [Claim and Count reference packages](alpha.md#two-reference-contracts) use kernel mode. For `Hence.Request.delivered`, the [verifier](../scripts/verify.py) permits the standard axioms `propext`, `Classical.choice` and `Quot.sound`. With `--trust native` you also trust native evaluation. With `--trust z3` or `--trust cvc5` you additionally trust the selected solver and its translation layer. Inspect the actual facts in `trust.json` or the adjacent report. See the [verifier policy](../scripts/auto_trust.py).

On Linux, `--trust native` can speed up Market, factory and ThreePool histories. Lake compiles [a fixed set of local evaluator modules](../scripts/native_replay.py) with the installed Lean and C toolchains. Only the verifier's generated `Request` loads these libraries. The delivery cannot select a library or supply code to this step. These builds trust the local toolchains and the Lake cache. The separate `leanchecker` run and the audit of native facts still apply.

Set `HENCE_NATIVE_REPLAY=0` to compare the same proof using Lean's usual evaluator. This keeps the native trust policy. The verifier also uses that evaluator if Lake cannot build the libraries. Once Lean starts checking a proof, any error fails verification.

The verifier constructs a target from your local source and the candidate package. Lean checks the proof of that target. An incorrect search heuristic can prevent a proof from being found. The kernel can accept a valid proof of a misformulated target, so the target itself needs review.

The file split provides no sandbox. Verification uses Python, Lean, Lake, the operating system, imported modules and local caches. The process imports some generator code. Use trusted versions and approved sources. Review external scripts and Lean files before executing them. For independent verification, run tools from your own trusted checkout.
