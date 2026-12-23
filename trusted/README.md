# Trusted components

Start with the [trust assumptions](../docs/trust.md). The [module list](modules.json) defines the audit scope. Lean derives the [statement dependencies](roots.txt) using the [closure template](AlphaClosure.lean.in). Run `python3 -B scripts/check_alpha_closure.py` from the repository root to check the list.

The [unpacked release](../docs/alpha.md) separates execution semantics in `execution/`, specifications in `specification/`, statements and dependencies in `statements/` and `definitions/`, verification in `verification/` and optional trust modes in `optional/`. The Git checkout keeps each source in one place, including the [EVM model](../Hence/EVM/Machine.lean) and [verifier](../scripts/verify.py).

The archive split follows the selected reference roots. For a different profile, also audit the verifier that builds its required statement and the additional module inventories below. The [alpha.3 engineering notes](../ALPHA.3.md) explain how to reproduce the counts and read per-request trust reports.

<a id="pool-deployments-in-the-beta"></a>

## Pool deployment inventories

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
[fixed_supply.py](../scripts/fixed_supply.py) and
[pool_project.py](../scripts/pool_project.py). The module list is a review
boundary. Changes inside an existing module still need semantic review.

<a id="statement-and-abi-review-in-the-beta"></a>

## Statement and ABI review

The [verifier](../scripts/verify.py) constructs the requested Lean type locally.
The [probe](DeliveryClosure.lean.in) checks that the result is a theorem in
the current request module with exactly that type. For a source account book
it checks the order and nesting of the conjunctions too. Replacing a proof
of storage conservation with a proof of local entry fails even if both
statements use precisely the same modules.

The [main inventory](delivery-roots.txt) and its [factory extension](factory-roots.txt)
cover 103 verifier profiles. Each entry names its required type and ABI
group. A line starting with `+`
includes an earlier group. Both sets must match exactly. The
[checker](../scripts/delivery_closure.py) selects the upgrade ABI according
to the two constructors and the presence of external readers.

| Family | Profiles | Scope |
| --- | ---: | --- |
| Auto | 6 | Creation and all finite direct frame histories for three constructor forms, with and without gas budgets |
| Successful entry paths | 2 | One deployment and a successful call history per method, with or without constructor inputs |
| Scalar properties | 8 | Model-only order and ratio claims and their links to deployments |
| Indexed relations | 6 | Storage refinement, execution and gas bounds with or without constructor inputs, including finite histories from installation, grants, debits and account fields |
| Account books | 6 | Base delivery, local entry, stored supply and input-only histories over checked keys |
| Binary functions and libraries | 3 | Inline substitution and two library dispatch modes |
| Library placement | 4 | Inline and linked hosts with either dispatch mode, for an installed address or a three-contract CREATE plan |
| Pure method properties | 5 | A source-only claim and its transfer to each of the four placement profiles |
| Upgrades | 24 | Version compatibility, indexed rights migration, proxy creation, constructor arguments, certified readers and finite sequences of funded calls |
| Static adapters | 3 | Single views with unrestricted or assumed results, a checked source or a pinned peer package |
| View routers | 3 | ABI-only and conditional results, certified peers with and without constructor arguments |
| Historical Market | 21 | Delivery, model, entry, token histories and receipt checks |
| Market factory | 4 | Factory and exchange deployment, registration, optional factory receipts or selected trading inputs with optional ABI coverage |
| Historical 3pool | 8 | External and linked delivery, traces, additional requests and constructor inputs |

For Market and ThreePool the verifier elaborates a second, reviewed list of
[mandatory clauses](ProtocolClaims.lean.in) against the same input declarations.
The [check](ProtocolCheck.lean.in) splits conjunctions in `Required` and
compares the resulting Lean expressions, including the exact arguments.
An implication containing a required fact fails. So does a claim about the
creation image where the runtime was required, even if the images coincide.
Clause order and additional guarantees can vary.

For Market replay this check also opens `NetworkDelivery`. It binds the input
audit to `selected` when the client supplied requests, otherwise to `workload`.
For ThreePool it checks the source and image obligations, both forecast rules
for linked peers and the post-prefix claims for histories. The list covers
the stated minimum for each profile. It does not inspect implementations of
the predicates, authenticate the input declarations or review extra claims
such as a gas comparison total. Those remain separate checks.

For `market-factory`, the [claim check](FactoryClaim.lean.in) also inspects
the ordered conjuncts of `Required`. Both `FactoryHistory.SupportsStart`
and `FactoryHistory.Supports` must refer to the same creation code and to the
configuration, images and entry site of `FactoryLink.Refines`. The first claim
establishes progress before selecting any trading participants or requests.
The second checks the selected journal against that ledger.
The exchange runtime must also satisfy `GatedService.TailIndependent`
for the full exchange program. This covers trailing bytes on complete static
exchange requests at equal frame gas. With `--history` the theorem must
also cover a successful factory deployment and the check of the supplied
transaction rows. With `--requests`, the claim must bind
[Selected](../Hence/Market/FactoryJournal.lean) to the same images, entry
site and factory address. With `--cover`, it must include `Covered` for those
same arguments and the same `chosen` value. All four profiles audit one
exporter that emits both ABIs.

The source-only issuance proof has a separate `issuance` group and no ABI
export. Its statement depends only on DSL modules. Run
`python3 -B scripts/test_delivery_closure.py` to check the inventory format
and rejection of weaker or reordered theorems. Exercise a real profile with
`hence build` and `hence verify` or `hence prove`. An inventory mismatch
lists the modules added or removed. Review each change against the requested
claim before updating a group.

This inventory tracks the modules defining the statements, separately from
proof axioms and runtime dependencies. Definitions can change within an
existing module. Additional Fixed profiles, extensions and standalone proof
commands outside the table need their own review. The pool deployment roots
above use a separate traversal.
