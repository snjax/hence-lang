# Core: one path from mathematics to verified bytecode

This is the working contract for the beta engine. It replaces per-operation and per-protocol profiles. Existing Auto, Fixed, Market and ThreePool profiles stay as regression only. Do not extend them.

## Goal

A developer writes the whitepaper of a protocol as mathematics in `.hence`. The compiler finds an implementation and hints. Lean proves one theorem per package:

> For these creation and runtime bytes, every caller, input, gas budget and call history, the behavior is the one the specification requires, except with probability at most `bound` over the hash oracle.

The theorem also says that no field is missing in the state it speaks about: two valid states with the same storage have the same value in every field.

Nothing is proved about the IR or the compiler. Both are untrusted. No rule may depend on a contract, method or field name.

## Specification language

* State, invariants, entities, relations of any arity, records, finite enumerations of peers, constructors, events, typed errors, external calls, contract creation and permitted reentrancy.
* Mathematics over unbounded `UInt`: equations, `= ?`, `min ? {…}`, `max ? {…}`, implicit curves, sums and products over finite index sets.
* **No loops, iteration counts, initial guesses, storage slots, packing, hash functions, checked-width arithmetic or solver names.** A bound on inputs appears only when it is part of the protocol.
* One grammar and one semantics (`Hence.Core.Spec`). Meaning is an endpoint returning a flow: done, typed or empty failure, or an external request with a continuation. Reuse `DSL.Fixed` flows and existing parsers where they fit.

## Reverts are behavior

The bytecode may revert only where the specification fails: a failed `require`, an underfunded debit, an undefined operation, no solution to a choice, a result that does not fit its ABI type, a rejected ABI request, a forbidden static write, a denied reentry, or a failed external call. Also when gas is short.

* Every admitted request succeeds with a **proved explicit gas bound** checked against a transaction gas limit (2^24 = 16,777,216 by default, the mainnet cap of EIP-7825). This is mandatory in the main certificate.
* A runtime check of a solver result never replaces a convergence proof. If the specification has a solution the code must return it.
* `hence explain` lists every revert condition of every method, implicit ones included.
* If values cannot be represented, the build fails and shows the reachable state. The compiler never adds a restriction.

## Storage

One layout scheme, chosen by the compiler and pinned in the package:

* Scalars at small slots. A one-address (or otherwise fitting) key uses a direct bank.
* Any other key: `slot = 2^161 ||| H(tag, k1, …, kn)` with one flat hash, plus a small offset for record fields. No nested hashing, no ID tables.
* A single value that an invariant determines from others, as an equation `a + b == c` does, may have no slot. The code then computes it. This is the compiler's choice by the gas estimate, and the report names the field.
* The forced bit separates direct and hashed regions **provably**. Probability only covers equal hashes at different preimages, including offsets.

The hash used by the `KECCAK256` opcode is a parameter `H` of the execution semantics. Theorems hold for every `H`; the deployed chain is the instance `H = keccak`. `storage_sound` is proved once: for a well-formed layout and an adaptive adversary with `q` oracle queries, `Pr[collision] ≤ bound`. A package only discharges a decidable well-formedness check and the fact that its bytes follow the layout. `LP.Separate`-style premises never appear in a Core certificate. No axiom about keccak is added. The random oracle reading is recorded in the trust report.

Selectors, event topics and CREATE addresses keep using concrete `keccak`.

## Implementation IR

`backend/core/`. Structured SSA over 256-bit words: arithmetic (including mulmod and double-word products), branches, loops, memory words, storage reads and writes by logical key, logs, calls, create, return and typed revert. Loops carry an invariant, a measure and an iteration bound **as hints**. Any generator, script or agent can produce IR. The stock lowering must handle ordinary specifications without help. IR to bytecode is one universal compiler with a pinned set of optimizations.

The compiler emits `hints.json`: basic block entry points, the symbolic state at each cut point, layout, loop annotations and gas claims. Hints are untrusted.

## Checker and prover

`Hence/Core/`. A reflective symbolic executor over the real `World.Execution` semantics, with one soundness theorem:

* Input: bytes and hints. It walks every path between cut points (entry, loop heads, external calls), computes symbolic stack, memory, storage, logs and gas, and returns a finite list of verification conditions.
* Soundness: if the conditions hold, `run` satisfies the endpoint's flow, for every gas budget, including rollback.
* Conditions are arithmetic over `Nat` words. A single tactic discharges them: bounds and no-wrap normalization, `omega`/`grind`, general nonlinear lemmas, then the selected solver (`native_decide`, Z3, cvc5 are allowed by TASK.md).
* An open condition is reported with its source line, path and assumptions.

General mathematics lives in `Hence/Core/Math`: rounding division, full 512-bit products, integer Newton iteration for monotone convex functions with floor division, bounded correction to the exact `min ?` / `max ?`, bisection for monotone predicates. A concrete curve only supplies automatically checked premises.

## Milestones

1. `Limits`-size local contract through Core.
2. `examples/fixed/Token.hence` unchanged: hashed allowance, no separation premise, no extra revert, cheaper than the indexed version.
3. **Slice:** one 3pool `exchange` with the curve as an equation, two certified tokens and rollback when the second transfer fails. Proves both the correct payout and success of every admitted exchange.
4. Whole 3pool and LP, then Uniswap V1 with its factory. Specifications entirely in `.hence`.
5. The remaining requirements of `TASK.md`: external contracts known by ABI, by stated assumptions or by bytecode; inline and separate libraries; an upgrade with a proven migration; explicitly permitted reentrancy; one model property carried to two implementations; deployment and call gas compared with solc, Solar and Lithe, with losses published next to gains.
6. Freeze, run all suites on one revision, unseen projects by a separate author, release.

`tests/core/milestones.json` holds the cases and `untrusted/core_suite.py` the negative controls. A milestone passes only there.

Verification time is part of the design. The gate runs the driver tens of times per contract, so the checker reuses the compiled engine, checks methods independently and in parallel, and stops at the first open condition when asked to.

## Working rules

* At least 80% of effort goes to the compiler, checker and tactics. At most 20% of tokens may go to manual Lean. The general soundness theorems count as engine work. A hand proof about one contract is diagnosis only: stop when the cause is known, keep a minimal regression, fix the general rule.
* Progress is the number of specifications that pass with no contract-specific proof or engine edit. Test every rule on at least two unrelated specifications.
* No `sorry`, no new axioms, no weakened statement. If a goal cannot be met, report it as open.
