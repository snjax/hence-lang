# Trust assumptions and audit scope

In the two release examples, the target statement links the approved source, ABI, creation code and runtime to the Lean semantics. For `Claim`, read `certify` in [verify_auto.py](../scripts/verify_auto.py). For `Count`, inspect `obligations` in [fixed_views.py](../scripts/fixed_views.py) and `obligation` in [fixed_post.py](../scripts/fixed_post.py). Check the premises about initial state, environment and successful transitions.

[Bytecode conformance](conformance.md) describes the guarantees about calldata suffixes, storage and reentrancy for each profile.

For [state publication](reentrancy.md), inspect `obligations`, `prefix_certificate`, `local_pair` and `attach` in [publication.py](../scripts/publication.py), including the pinned runtime bytes for callees. Include `Coherent`, `Linked`, `Reenters`, `Direct.graph`, `WriteSet.Confined`, `WriteSet.PrefixConfined`, `Surface.StableReads`, `localOnly` and `Direct.clearOnly` when reviewing dependencies. The proof refers to the code listed in the catalog. The operator must ensure that the deployed network matches it.

For the default account book build of [Token.hence](../examples/fixed/Token.hence), review the [source interpretation](../Hence/DSL/Fixed/Source.lean), [literal byte selection](../scripts/fixed_source.py) and [delivery target](../scripts/fixed_pair_certificate.py). The checked `Bound` proposition fixes the parser result, endpoints, events and typed errors. Lean checks that the [specializer](../Hence/DSL/Fixed/BookSource.lean) produced the declared endpoints. Review the account book interpretation itself, since that definition assigns meaning to the accepted equations. The history theorem assumes distinct storage keys for the pairs in scope and coverage of the pairs accessed. With `--engine auto`, [indexed storage](conformance.md#indexed-storage) instead limits allocation to 2^95 − 2 distinct spenders over the lifetime of the token.

<a id="core-engine"></a>

## Core engine

**Pending.** The beta engine is in development, and not all of its [milestones](../BETA.md#milestones) pass. This section describes what a reader of its certificates will have to believe, so the assumptions can be reviewed early. The rest of this page describes alpha.3.

| Assumption | Why it is needed | What it does not cover |
| --- | --- | --- |
| The specification says what you want | The theorem compares the bytes with the approved source | A wrong price formula in the source gives a correct proof of a wrong price |
| The Lean model of the EVM matches Cancun | The theorem is about the model's execution | Other forks, consensus rules and client bugs |
| Keccak-256 behaves like a random function | Storage uses hashed slots for tables with several keys | See below |
| Native Lean evaluation is correct | Large finite checks run as compiled code | The report lists every fact established this way |
| The C compiler that ships with Lean translates the engine correctly | The finite checks and the questions to the solvers run as this machine code | With `--tactics interpreted` no such code takes part. The report says under `tactics` which way it was |
| Z3 and cvc5 are right when they answer `unsat` | Linear conditions about numbers are left to them, and the answer of one is enough | `unknown`, a limit or an error proves nothing |
| Our translation gives the solvers the condition that Lean has to prove, and the answers about its cases are put together correctly | Lean sees only the answer, not the query | See [below](#solvers-and-native-evaluation) |
| The compiled engine in `.lake/build` was made from the sources beside it | `core.py` asks Lake whether anything has to be compiled again, and Lake compares the sources with its own records | A compiled file that somebody replaced. Lake does not notice it. If others can write to that folder, delete it and build the engine again |

The compiler, its intermediate representation, the hints and any generated implementation are not trusted. A mistake there can only make a check fail.

### What the theorem says

The theorem of a package without an upgrade is [`Open.Guarantee`](../Hence/Core/Sound/Open.lean). It speaks about histories: any number of transactions in which other people's code runs before, between and during the calls of the contract. That code can do anything the EVM allows, also with instructions that our model does not know.

| Claim | Where it stands |
| --- | --- |
| A call that succeeds returns what the specification says, stores the new state and writes exactly the declared logs | `Acts.done` |
| A call reverts only for a reason in the specification and with its error data. A call that the specification accepts succeeds if it has enough gas | `Acts.failed`, `Acts.done` |
| Enough gas is the stated bound plus the gas that the called and created contracts used. Refused calls do not count | `Acts.short`, `Talk.used` |
| A contract that is called gets all the gas that is left, except for the stated bound and the 64th part that the EVM keeps back. So a call to another contract does not fail because this one was stingy | `Visit.Meets.fed`, `Fed` |
| A successful call changes nothing else: no balance, nonce, code or storage of anybody. Whatever else changed, the called contracts did it | `Threads`, `Alone` |
| A creation ends as the constructor says, and between two transactions the storage holds a state that the specification can reach | `Begins`, `Settles`, `Explained.now` |
| Every call comes to an end if the calls it makes do | `Path.ends` in [Likely.lean](../Hence/Core/Sound/Likely.lean) |
| All of this fails only if two hashed inputs collide, and that is almost impossible | `Guarantee.likely`, see [below](#the-hash-function) |
| Any run of our EVM model is such a history | `Certificate.mined` in [Runs.lean](../Hence/Core/Sound/Runs.lean) |

It does not say:

* anything about blocks after the time that `--clock N` sets, if you use this option. The theorem then holds as long as every block time is below 2^N seconds, and the report shows the number as `clock`. Without the option `clock` is `null`, and the theorem holds for every block time.
* anything about a contract that was created in another way than with this creation code and some arguments behind it. Equal runtime code is not enough.
* that a call which reverts asks other contracts only what the specification says. After the failure is certain it may call others. Nothing of it remains except the gas used.
* anything about a contract with certified callees or assumptions once one of them turns out to be wrong. What happened in earlier transactions stays true.
* anything about a contract with a library (`--library`) once the account of the library holds other code. While that account is empty, a method that asks the library can revert without effect. The same can happen at a call depth of 1024. The report says so under `libraries` and `deployment`.
* that a method can succeed. The report shows one creation that succeeds and, for each method, a successful call that was run on the model. For a method the entry can be `null`. Then the package shows none, which does not mean that there is none.
* that our description of foreign code covers a real chain. The rules for `CREATE2`, `SELFDESTRUCT` and precompiles of other contracts are definitions, and no proof compares them with a client.

### Instructions outside of the model

The model has the instructions that the compiler uses, and refuses the others: `SDIV`, `SMOD`, `ADDMOD`, `EXP`, `SIGNEXTEND`, `SAR`, `MSTORE8`, `ORIGIN`, `GASPRICE`, `EXTCODECOPY`, `EXTCODEHASH`, `BLOCKHASH`, `COINBASE`, `NUMBER`, `PREVRANDAO`, `GASLIMIT`, `CHAINID`, `BASEFEE`, `BLOBHASH`, `BLOBBASEFEE`, `CALLCODE`, `CREATE2`, `SELFDESTRUCT` and every byte that Cancun does not define, except for `INVALID`.

If the code of a package can come to one of them, `verify` rejects it with the reason `unsupported`, so [no such contract gets a certificate](../scripts/test_core_mutants.py). As a part of a constant the same bytes do no harm. The code of others may use all of them.

### When `verify` gives no answer

`verify` need not come to an end on a package that somebody made to keep it busy. It follows a constructor step by step, so an endless loop in the creation code can cost it hours. The compiler writes no such code. If you check packages of others by a program, set a time limit. Only the status `verified` accepts a package. No answer, a time limit or a crash does not.

A [test](../tests/core/machine/test_model.py) runs random programs in the model and in Anvil. In all our runs the two agreed. A program that comes to a refused instruction compares nothing, and the test says how many did.

### The hash function

Two different table entries could share a storage slot if their hashes collide. No proof can exclude this for a fixed hash function, because collisions exist. Older profiles either avoid the question with permanent IDs or assume that the keys in use are separated. Core will do neither.

* The execution model takes the hash of the `KECCAK256` opcode as a parameter. A theorem holds for **every** hash function under which the queried inputs do not collide. No axiom about Keccak is added.
* A fixed bit in each hashed slot keeps the tables apart from ordinary fields. That separation holds for every hash function and needs no probability.
* For a uniformly random hash function, the probability of a collision is at most `q · (q − 1) · 2^f / 2^256`. Here `q` bounds all hash queries made by anyone, including the attacker's own computation, and a table record has at most `2^f` fields. For `q = 2^64` and four fields that is below `2^−125`.
* Lean proves this bound for an attacker who creates contracts, runs any other code and adapts to earlier results, as `likely` in [`Open.Guarantee`](../Hence/Core/Sound/Open.lean). In `q`, 30 gas burned by our contracts count as one query. The field `exact` of the same theorem states correct behavior for every hash function without a collision. The report shows the bound under `storage`.
* The deployed chain uses Keccak-256, which is not a random function. Applying the bound to it is the **random oracle assumption**. It is a standard heuristic and not a theorem.

Selectors, event topics and contract addresses use the concrete Keccak-256.

### Solvers and native evaluation

[TASK.md](../TASK.md) allows both in the trusted base for the first release. In alpha.3 you opt in with `--trust`, as described under [trust modes](#trust-modes). Core uses both without an option, and the report of each package says what its proof rests on. The report about a [property](core-language.md#properties) has the last three fields too.

| Field | What it lists |
| --- | --- |
| `axioms` | Axioms of Lean's logic. The [gate](../untrusted/core_suite.py) allows `propext`, `Classical.choice` and `Quot.sound` only |
| `native` | Facts that Lean established by running code instead of reducing it in the kernel |
| `solvers` | Conditions that Z3 or cvc5 decided. Empty if the proof needs no solver |
| `tactics` | Whether Lean interpreted the search for the proof or ran it as machine code |

**Z3 and cvc5.** The prover asks whether a condition has a counterexample. Z3 gets every question. If it does not decide one quickly, Z3 and cvc5 work on it at the same time, and the first answer counts. If either of them answers `unsat`, the condition becomes an axiom of this certificate, and `solvers` names it. Lean checks neither the answer nor the query. So you believe Z3 and cvc5, each of them alone, and you believe that our [translation](../Hence/Core/Tactic/Solver.lean) states the same condition. The translation reads natural numbers with sums, differences that stop at zero, products and quotients with a constant, comparisons and logical connectives. It leaves out a premise that contains anything else and does not ask at all if the conclusion does. [Small examples](../tests/CoreSolver.lean) check each operation.

Some queries are too hard for one question. Then a [small program](../scripts/solver_server.py) asks about each case of the choices that the query contains. Z3 also confirms that these are all cases, and it proves intermediate values before they are used. You believe that the program puts these answers together correctly. The [search](../scripts/solver_unknowns.py) for useful values is not trusted. [Tests](../scripts/test_core_solver.py) give it wrong values and leave out cases.

`verify` asks the solvers again and accepts only answers from the same run. It also evaluates every fact under `native` once more before it prints the report. An axiom that merely has such a name is [refused](../scripts/test_core_trust.py). A query gets the same answer in every run, because the limits count the work of the solvers. Only a solver that hangs is ended by the clock. Two runs can still find different proofs of the same theorem, so their lists can differ. The programs of the engine stop if they find no Python with the [pinned versions](../requirements-solvers.txt) of Z3 and cvc5, and print the command that installs them.

**Machine code.** `hence build` runs the tactics as [machine code](../scripts/core_native.py), made by the C compiler that ships with Lean. So does `verify`. The kernel of Lean checks what the search finds, so a wrong translation of the search alone cannot prove anything. But the native checks above run as this machine code as well, and so does the part that asks the solvers and remembers their answers. For these you trust the compiler. `--tactics interpreted` does without it and takes several times longer.

Replacing solver answers and native checks with kernel proofs is planned after the release.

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
