# Hence protocol architecture

**A release covers one version of a contract system and the allowed transitions into that version.** The developer specifies behavior over `Nat`. The protocol owner approves the specification before implementation. The optimizer chooses algorithms, storage layout, library boundaries and bytecode. Release requires independent verification of a theorem about execution of **those exact bytes**.

This document describes the design and experiments. The [implementation status](README.md) lists verified properties, artifacts and build commands. The [early Lean example](#example) and [experiment results](#status) provide background.

[Proofs](#proofs) · [Trust](#trust) · [DSL and ABI](#dsl) · [Contracts and libraries](#world) · [Storage and upgrades](#upgrade) · [Code generation](#generation) · [Release](#release) · [Example](#example) · [Verification plan](#status)

<a id="proofs"></a>
## 1. What Lean checks

```mermaid
flowchart TB
  D["Approved DSL and import versions"] --> S["S · protocol transitions and observations, Nat"]
  S --> P["Properties of S · optional Real"]
  S --> G["Implementation search"]
  G --> B["B · initcode, runtime, addresses, configuration"]
  F["EVM semantics of the selected fork"] --> T["Execution theorem B ⊑ S"]
  S --> T
  B --> T
  U["Upgrade policy S₁ → S₂"] --> S
  U --> T
  P --> H["Release guarantees"]
  T --> H
```

### Two independent branches

| Branch | Subject matter of proof | What can be changed independently |
|---|---|---|
| `Protocol` | `S` Discrete Specification: Conditions, Initial Conditions, Allowed Outcomes, Mandatory Success, Errors, Interactions, and Updates | Implementation, layout and optimization strategy |
| `Implementation` | Executing a specific set of `B` bytes on the `F` fork implements `S` | Optimizer, generation languages, proof decomposition |
| `Properties` | For all allowed histories, `S` has the `P` property, so that history comparisons and an independent ideal model are allowed. | Properties and Proofs Without building Contracts |

`Protocol` is the common entry of two branches. `Properties` only imports it, its mathematical libraries, and its models. It does not have bytecode, EVM, layout, IR, and a solver as a source of truth. `Implementation` is built without importing `Properties`. Only the module of final investigations connects the results. `Real` is not required for the basic certificate. The owner may require specific properties for release.

### Meaning of the root theorem

The entries below are statements diagrams. An executable example is given in [design](design/Check.lean). Let `D` record the approved inputs of the task, including `F`, `S`, the initial world or rules for its creation, resource policies, observations, dependencies, and updates. `B` captures a specific release. The letter `W` represents the entire world, and `s` represents the common logical state of the protocol with all its versions.

```text
Release D B =
    WellFormed D
  ∧ AllowedBundle D B
  ∧ BootCorrect D B
  ∧ AllExecutions D B
  ∧ RequiredProgress D B
  ∧ AllUpgrades D B
```

| Part part | Obligation |
|---|---|
| `WellFormed` | The initial area is not empty. Requirements for the outcome are defined for each valid input. Mandatory successes are achievable, mistakes take precedence, freedom of choice is declared. Every version and every supported transition has agreed entry rules. |
| `AllowedBundle` | Addresses, code, initial parameters, storage scheme and versions meet predefined requirements. |
| `BootCorrect` | With zero PC, the creation, parameters, factory, dependency initialization, exact runtime installation and all failures are checked. For the import of a working copy, the initial connection with the world has been checked or it is clearly a conditional certificate. |
| `AllExecutions` | For **each**, the real-world execution of all input bytes, gas values, nesting, and environmental behavior has a consistent history of `S`. Requests, outcomes, effects, observations, and state to continue |
| `RequiredProgress` | There's a budget that's achievable for a claimed class of queries, and with sufficient resources and approved **each** environments, execution produces a predetermined outcome, and in particular, mandatory success is successful. |
| `AllUpgrades` | Each allowed code change path retains a predetermined version relationship and puts the entire new theorem into a state where the entire new theorem applies. |

`AllExecutions` includes small gas safety. `S` has rules for resource outcomes, separate from business errors. The specific exhaustion of the gas is based on the semantics of `F`. Substitution of `REVERT` by exhaustion of gas on a sufficient budget is prohibited. The budget is set for the area of data sizes, state, depth and answers, check with the limits of the fork and the project limit. The transmission of gas to the child frame takes into account [rule EIP-150](https://eips.ethereum.org/EIPS/eip-150). No arbitrary external code should be required to agree to the translation. For this case, an accurate response to the revert is required.

### Why it is enough to check the proposed proof

For proof, you can choose the ratio `R(W,s)`, connecting all instances, phases and physical representations. The approved `Observe_D` projection links the physical history to the query, response, logs, interactions, and effects in `S`. It’s totally wrong, even for incorrect requests. The missing `D,B` indices in the formulas are fixed.

```text
Start_F(D,B,W) → ∃ s, Init_S(s) ∧ R(W,s)
R(W,s) → Represents(D,B,W,s) ∧ Valid_S(s)

R(W,s) ∧ Run_F(W,input,raw,W′)
  → ∃ s′, Step_S(s, Observe_D(input,raw), s′) ∧ R(W′,s′)
```

`Start_F` here describes entry into operation after proven deployment or importation. The creation itself and its failures are included in `BootCorrect`. `Represents` is defined through a published schema and verified codecs. For each physical state, the logical content of all constant fields is unique. The supporting proof may depend on history. The state at the end of the step becomes the input of the next step, including the version boundary.

The obligations cover the **everything** initial worlds and all extensions of each associated state. `R` can be stronger than invariant DSL. From the initial case, preservation and induction by history, the inclusion of tracks is obtained. The `R` itself, the IR tags, the transition table, and the achievability hints disappear from the user’s formulation. Empty `R`, the choice of a convenient branch of actual execution and the filter "processed requests" can not serve as proof.

The specification allows you to select one of several DSL results. With the only acceptable outcome, we get a match. Compliance is jointly responsible for inclusion, completeness and progress. For every valid request from the achievable world, there must be an outcome in `F`, including exceptions. A partial interpreter who does not give an outcome does not fulfill this duty. For the properties of `∀ t ∈ Traces(S), P(t)` and `∀ t u ∈ Traces(S), Q(t,u)`, inclusion is sufficient. Transferring the achievability of a particular result, the existence of an alternative, or vivacity requires a separate theorem. [In Lean](design/Traces.lean) tested induction, both universal transfer rules and the existence of history for any list of requests to the total automaton.

<a id="trust"></a>
## 2. Minimal trusted computing base

**Generator errors should result in failure of verification, unnecessary costs, or the choice of other permitted implementation.** Warranty refers to behavior that is approved in `D`.You cannot correct an erroneous invariant, too wide tolerance, or nonconformity of a formal EVM real-world network by proof of implementation.

| What remains at the base | How to reduce trust |
|---|---|
| Lean verification core, logic, and approved basic axioms | No solver axiom, `sorryAx`, `native_decide`, or substitution of the computation with the native result. The project maximum allowed is `propext`, `Classical.choice`, `Quot.sound`. |
| The meaning of DSL and the approved problem | A small typed tree with one definition of semantics in Lean. Approved tree with allowed imports, ABI roles, observations, initial conditions, error policy, gas and versions. Unknown predicates and assumptions are prohibited |
| Formal definition of EVM selected fork | One Reference Semantics of the World, Transactions, and Frames. All quick interpreters prove their conformance. Primitives used in the theorem have mathematical definitions or are explicitly marked by external premises. |
| Peace docking and specifications | A brief, open definition of correctness. What inputs and effects are visible, how ABI connects objects, what requires success, what version transition is legitimate. Candidates cannot substitute their `decode`, `observe`, `allowed` or smaller domain of worlds. |
| Release binding | Independent reading of the bytes being checked, network parameters and addresses, comparing the expected approval with the verified one, controlling the actual package being sent. |

**Macros can be taken beyond trust.** If the user approves only the source code, he trusts its analysis and disclosure. The preferred option is to approve a small canonical tree, understandable disclosure and changes with respect to the past release. Independent analysis or proven translation connects the text to the tree. Before its appearance, it is the tree considered that is the source of meaning. Viewing only a beautiful print from the generator leaves the printer in a trusted part.

**Off the ground.** are LLM, algorithm search, Yul, solc, Vyper, assembler, optimizer, linker, profiler, layout scheduler, disassembler, character performer, correctness condition generator, tactics, Z3, cvc5 and cache. Their results are admitted as data and proof. Correctness of library lemmas, transformations and verification algorithms is confirmed by the kernel. Their computational efficiency does not affect the meaning of `Release`.

### Independent acceptance

1. Set `D`. Every change in the requirements creates a new problem with a visible difference, and the parameters chosen by the optimizer have limitations in advance.
2. After selecting `B`, an independent party builds **target** `Release D B` from its definitions and literal bytes. Only the approved parameters of the medium can remain quantified. In particular, you cannot replace the runtime constant with “there is a program.”
3. In an isolated environment, a generator builds a solution. In a clean environment, the purpose and transitive definitions are checked, then the kernel re-checks the proof and dependencies. An untested plugin, serialized environment, or `.olean` will not be executed during the acceptance process. Landmark is [Lean Recommendations on Verification of Untrusted Decisions](https://lean-lang.org/doc/reference/latest/ValidatingProofs/). A single `#print axioms` test does not detect a task substitution.
4. An independent process allows only a verified package to be signed. Release with other arguments of the constructor, addresses, factory code, library or immutable substitution requires re-binding. Hashes are useful as indexes. The substitution of the equality of bytes by the equality of hashes introduces a cryptographic assumption.

<a id="dsl"></a>
## 3. What the developer writes

Each contract lives in the same file as the imports. One interface source specifies the constructor, external methods, reads, events, errors, and types of outgoing calls. `implements ABI.Token` requires precise coverage of the selected interface version. Extensions are announced separately. The relationship of the arguments on the position is checked along with the roles. Mathematical roles that are lost in the ABI JSON are assigned once in the imported adapter.

The target syntax fragment from [FixedToken](experiment/FixedToken.lean) shows initialization and translation. The rest of the interface members are omitted.

```lean
contract FixedToken implements ABI.Token {
  entity Account(owner: address) { balance: Nat }
  relation limit(Account, Account): Nat
  const supply = 10^24
  invariant sum(Account.balance) = supply

  constructor() {
    let creator = Account(msg.sender)
    require creator != zero else ERC20InvalidReceiver(creator)
    creator.balance = supply
    emit Transfer(zero, creator, supply)
  }

  transition move(src: Account, dst: Account, value: Nat) {
    require dst != zero else ERC20InvalidReceiver(dst)
    let available = src.balance
    require available >= value else ERC20InsufficientBalance(src, available, value)
    src.balance = ?
    dst.balance += value
    emit Transfer(src, dst, value)
  }

  external transfer(to: Account, value: Nat) {
    let src = Account(msg.sender)
    require src != zero else ERC20InvalidSender(src)
    move(src, to, value)
    return true
  }
}
```

`entity` is an object with a key, `relation` is a variable value on the tuple of objects. `transition` is an internal junction limit that can bind the return value. Only external ads are included in ABI. Events and errors receive types from the same interface.

### Equations and errors

* The numerical values and protocol ratios live in `Nat`. Address, identity, Boolean conditions and bytes have their own types. The width of ABI limits the entry or conceivability of the output. Intermediate values can be arbitrarily large. Machine arithmetic appears in the proof of implementation.
* It has a zero base for **everyone** keys. The constructor equations are then applied. Fields without an initial value are zero. In a normal transition, unmentioned fields are retained. For the sum of objects, a finite set or a finite carrier without duplicates with proof of completeness is given.
* `let` fixes the value at the input of a given phase or names the calculated expression. The simultaneous equations of this phase do not change the meaning of the following reads. The intermediate variable does not require the allocation of memory in EVM. `=` assigns a base, `= ?` allows for an unknown base, defined by constraints. There is no appropriation, the former value is taken. For each actual cell, after the allowance of the matching keys, one equation applies.

```text
debits ≤ base                     result + debits = base + credits
```

In the example, `src.balance = ?` specifies an unknown `x` base. From the consistency of the amount and the immutability of other accounts follows `x + value = available`. When the addresses match, the total of the same cell is `x + value`, that is, `available`. A clear inspection of the coverage makes the right mistake. You can write `src.balance -= value`. Then `debits ≤ base` requires coverage even to translate itself without an explicit `require`. Two contradictory bases are rejected. The ordinary subtraction has a certainty condition, the division requires a non-zero denominator. If you want to truncate to zero, the developer chooses a separate mathematical operation.

* The arithmetic operations being tested have a default behavior when the region is violated. For example, a shortage of funds at `-=` gives an empty `revert`. Explicit verification determines the early typed error and its arguments. The order of competing errors is fixed. Contradiction of arbitrary postulates, unproven overflow of a physical word or time-out search for a solution do not give the right to an additional revert.
* Mandatory success requires the existence of a solution and the singularity of publicly defined parts, or an explicit range of choices. For an invariant used as an equation for `?`, the existence of a solution is proved separately. For a recognized library translation scheme, it is possible to verify the `value ≤ available` area with an empty default. For an arbitrary `?` with no defined fault area, the absence of a solution at the mandatory input is a specification error. The optimizer can select any permitted margin of tolerance. The cost of a statically proven excess condition in bytecode is zero. Checking a condition that depends on the request sometimes requires a code.

### ABI and context

Each call has its own `msg.sender`. The constructor gets the context of creation. External self-calling via `CALL` creates a frame with the address of the calling contract as the sender. Local `transition` inherits context. Argument `to` in ABI is of type `address` and is allowed to the object of the callee. If the search is partial, the specification determines the outcome of the absence. Results, topics, and event data, as well as failure data, are associated with logical values in the opposite direction.

Verification from PC 0 determines the outcome of **each** calldata string. Method and error selectors, as well as event themes, are calculated from canonical signatures with a verified Keccak definition. JSON and the proposed constant table are checked against the approved interface. In case of conflict of four-byte selectors of methods of one interface, release is prohibited. Separately, `receive` and `fallback` are given. In a standard closed interface, an unknown request is rejected. Search of the selector through any arithmetic expression is allowed with proven classification and accurate comparison in the final branch. You cannot distinguish the intentions of two senders who send the same bytes.

For the compatibility profile, the version and configuration of the decoder are recorded, including the minimum length, permissible tail, high bits, iconic expansion, displacements and boundaries of dynamic areas, nested arrays, `payable`. For the static part, there are already [experiment](experiment/dispatch/README.md) and [classification lemma](experiment/dispatch/Classification.lean). [Standard ABI](https://docs.soliditylang.org/en/latest/abi-spec.html) sets the format. The reception policy of bytes by the decoder requires its own definition. Tests against solc are useful for reconciliation, but a statement of formal equivalence of a particular version requires separate proof. The undescribed type blocks the release.

### Additional protocol properties

The payment of `q` at the positive denominator `d` can be determined by two inequalities `q·d ≤ n < (q+1)·d`. For an absolute error `δ` and relative `p/r` between integer coordinates `a,b` is enough for `r > 0` to require

```text
r · distance(a,b) ≤ r · δ + p · b
```

`distance` is the distance of two natural numbers. For a non-integral root, the library sets a discrete predicate by comparing polynomial signs at rational boundaries with purified denominators. The coefficients of different signs are transferred to different sides. Multiple dots require a common `D` witness and common coordinates where the model requires it.

Only a set of properties defines the ideal surface, proves the existence and choice of the root, equivalence or one-sided sufficiency of the discrete criterion. The error and rounding sign of the payment are different from the admission to the coordinates. If several results are allowed, the proof must cover all of them. To compare histories, the same future requests and environmental conditions are recorded, and failures, quotations and execution thresholds are also compared. [Experience with rounding](experiment/rounding/README.md) shows why a local boundary is not enough. The condition “there is a suitable history” does not provide a guarantee for every choice of optimizer.

<a id="world"></a>
## 4. Contract execution

### Reference machine

In the first profile, it is proposed to fix Cancun for comparability with the experiment. It's a separate target. Release to the network requires the semantics of a real fork and re-check the affected theorems. When crossing a fork, a presentation preservation lemma is needed for continuing instances.

The basis is one definition of Lean for world transitions and executable frames, including creation, code installation, and transactional effects. The choice of a finished model requires an audit of its definitions, assumptions and completeness. [EVMYulLean](https://github.com/NethermindEth/EVMYulLean) is a candidate for this evaluation. [Ethereum Execution Layer Specifications](https://github.com/ethereum/execution-specs) provides executable comparison points and conformance tests. Passing the tests doesn't prove semantics match.

| Scope | What you need to model |
|---|---|
| Peace. | Accounts, ETH balances, nonce, code bytes, storage, account existence and creation, code change rules, precompiles, block context and transactions |
| Transaction | Budgets, entry costs, warm and cold calls, gas returns, transient storage, reverts log, logs, changing the world after external failure |
| Footage | PC, byte memory and its extension, stack and limits, calldata, returndata, `value`, `sender`, `address(this)`, code address, staticity, depth, remaining gas and continuation of the caller |
| The life cycle | Create through transaction and factory, `CREATE` and `CREATE2`, constructor with nested calls, check and place runtime, including parameters and immutable, [SELFDESTRUCT](https://eips.ethereum.org/EIPS/eip-6780) rules of the selected fork |

Distinguish between success, `REVERT` with data, call failure, exceptional stop and proof-of-concept error. Frame failure reverts the affected area according to the fork. Gas, transaction fees, and other external effects are not required to disappear. The step limit of a symbolic performer is not a gas. Any achievable unsupported command means unsealed proof.

### Contract instances and nested calls

The graph node specifies the role, identity of the instance, storage address, code selection method, and current version. The edge specifies the call type, acceptable targets, ABI, the value, the action of the external side and the control point. Global state is a family of local states and **generalist**, for example, the relationship of the obligations of two pools with the balances of one token. The match of addresses is necessarily disassembled or excluded by the verified installation condition. Factories receive an inductive rule for expanding the graph with each new instance.

Each entry point must have proof in three situations.

1. In the normal state, including direct implementation call, proxy, dispatcher, initializer, library or factory.
2. An incomplete external call with an available state for all participants, which includes callbacks, re-calls, and sequences of reads from different contracts.
3. When returning to the parent frame, including its subsequent revert. The success of the child frame does not mean the fixation of its records and events in the transaction.

The pure part of the action is given by simultaneous equations. If the action transfers control, `S` further describes the permissible interactions and **condition permitted to be observed**. For a simple profile, the library specifies a single consistent snapshot of all public reads and explicitly declared re-modification failures. In a more complex profile, intermediate phases with invariants are allowed. The binding to the image is valid until the announced phase change. It is impossible to choose the “old” or “new” price independently for each reading. Installing a lock is one of the ways of implementation, its errors and gas are also checked.

At the `CALL` boundary, the proof gives control to the invariant phase and retains the obligation to continue. Once it returns, it works with the entire permissible changed world. The call type, target, ETH, bytes, `false` result, empty or incorrect answer, other people's errors, size and copying of data, changes in someone else's state and order of logs are checked. Even an observation made inside a later cancelled branch could influence the behavior of the other side. In the proof log, observations during execution and recorded transaction results differ.

* Accurate bound bytes are executed for own code, or an already proven theorem about them is applied. Cycles A → B → A are closed by a general induction of the actual transitions of the machine or a reasonable decreasing measure. You cannot accept proof A on the basis of B and proof B on the basis of the same incomplete A.
* For an arbitrary external address, security is demonstrated for any acceptable behavior of EVM. A broader response model is allowed if it is proven to cover all actual performances. An arbitrary external token is not required to keep records as the pool expects.
* The guarantee of a specific externality, such as the crediting of `n` coins, is closed by the dependency theorem or made into an explicit condition. The condition for an external proxy covers its versions and the update mechanism. ABI defines the format by itself. For [ERC-20](https://eips.ethereum.org/EIPS/eip-20), `false` returns are processed separately.

### Inlining and linked libraries

One library specifies a mathematical relationship with parameters, the result, the read-write area, and the interactions allowed, and the generator can select individually for each use location.

| Option | Additional obligations |
|---|---|
| Inline or Internal Transition | Local compliance, stack and memory retention of the caller, verified continuations, absence of unnecessary observations |
| Separate code via [STATICCALL](https://eips.ethereum.org/EIPS/eip-214) | Proven choice of unalterable code or valid versions, interface, purity of the result, nested reads, gas transmission, depth and failures. |
| Independent contract through `CALL` | Own state and identity, new sender, ETH transfer, public entry availability, exact relationship between states and bounce handling |
| Common code through [DELEGATECALL](https://eips.ethereum.org/EIPS/eip-7) | There are different code addresses and different storage owners, and the sender and the parent value are saved, and the proof is parametrical in the host layout, including protected fields, logs, context, and [transient storage](https://eips.ethereum.org/EIPS/eip-1153). |

The outlet library adds an address that can be called separately. To conceal a step, a lemma is needed on the permissible internal interaction with a fixed projection of observations and on the preservation of mandatory progress. Code, available gas and depth can be observed by another contract. If the takeaway changes the required `S` visible call path, the candidate is rejected. For example, mandatory success at extreme depth may not have room for additional frame. Then inlaying or a proven local spare branch will do. Two implementations of one `S` may differ within its permitted tolerances. The statement of their complete interchangeability is stronger and requires separate proof.

<a id="upgrade"></a>
## 5. Storage and upgrades

### Storage requirements

The entity declaration does not contain physical slots. From the first version, a separate storage scheme is published. For each field, a stable identifier, type and unit, keys, default value, owner, codec, slots space, bit range, appearance version and write right are recorded. Rename does not change the identifier. The remote area remains reserved until proven release. Separate areas are allocated for administration, implementation selection, blocking and migration.

The preferred profile is to save existing areas, add new ones, and change codecs through explicit versions. The fields stacked together have proof of the preservation of adjacent bits. Each version requires the laws of reading and writing, the values of the empty area, the imaginability, non-intersection or correct sharing, and the preservation of all other fields and others' instances. They are being tested for **keys**, including objects that have not yet been created. A compact and extended view requires a single logical decoder. The regime marker and the reverse transition are in the same proof.

For compatibility with existing proxies, [slots ERC-1967](https://eips.ethereum.org/EIPS/eip-1967) and, if necessary, [ERC-7201](https://eips.ethereum.org/EIPS/eip-7201) are considered. These conventions alone do not prove storage separation.

**A separate problem is the keys of hashed tables.** Standard [mapping](https://docs.soliditylang.org/en/latest/internals/layout_in_storage.html) cannot be justified by Keccak's global injectivity. Already, a pair of addresses gives more possible keys than 256-bit slots. You need a choice that you can see when you receive it.

* For limited keys, an arithmetic partition with proven ranges. For more complex keys, a structure with an explicit key comparison and match allowance is possible, proven by the capacitance and boundary of the gas. Capacity requirement must follow from the specification or be explicitly agreed upon in it.
* For a compatible hashed layout, a conditional result with a specific hypothesis about the actual keys used, including all versions, service slots, and aliases. Such a release does not receive the mark of unconditional verification. The universal specification of the unlimited power table and the requirement of the final guaranteed capacity may be incompatible.

### Two proofs per upgrade

The developer claims the `Carry₁₂(s,t)` link at `Nat` level regardless of the candidate for the migraine. By default, all previous logical fields for all keys and external rights, unchanged roles and units are saved. New fields get zeros. A clear law of conformance is needed to transform scale, divide assets, change powers, or terminate a right. Repackaging with an unchanged model can be expressed as the same `Carry`. If a specific migraine operator suggested loosening the link, that is a change in requirements.

**The math part.** The update area is predefined. For a normal update, it covers all achievable states of the older version in the permitted phase.

```text
Reach₁(s) ∧ UpgradeDomain₁₂(s)
  → ∃ t, Carry₁₂(s,t) ∧ Entry₂(t)

Reach₁(s) ∧ UpgradeDomain₁₂(s) ∧ Carry₁₂(s,t)
  → Valid₂(t) ∧ Entry₂(t)
```

`Entry₂`: The states of which V2 is certified, including future updates. They may differ from the states after a conventional V2 constructor. When new input states are added, the properties of V2 are also rechecked. Separately, the uniqueness of transfer or the declared degrees of freedom are proved. If you want to preserve the behavior of the old API, you add a simulation of future calls for a compatible subset, including errors and events.

**The physical part.** Declare `Rᵥ` as the connection of the logical version to the actual world. `Switch_F` includes the execution of a real controller, proxy and migraine from precise bytes, with input data and full observation.

```text
R₁(W,s) ∧ Reach₁(s) ∧ Switch_F(W,request,out,W′)
  → match out with
    | committed =>
        Authorized(W,request) ∧ UpgradeDomain₁₂(s)
        ∧ ∃ t, Carry₁₂(s,t) ∧ Entry₂(t) ∧ R₂(W′,t)
             ∧ Installed₂(W′) ∧ AllowedEffects₁₂(W,W′,out)
    | rejected =>
        AllowedFailure(W,request,out) ∧ Restored₁(W,s,W′,out)
```

`Restored₁` restores protocol state, routing, and rights to real-world revert rules. Progress for the permitted request under the promised budget is mandatory separately. All conventional methods and nested calls must retain the law of version choice. Proof of one `upgrade` function would leave the other implementation paths untested.

### How to update the system

1. Prepare the code and data of the new version. Check the direct inputs to already placed, but not yet active components. Authorization connects the source version and instances, network, addresses, exact code, parameters, schema, and one-time transition number.
2. Prefer atomic switching in the absence of incomplete application frames of the affected components. This fact must follow from the entry control protocol. If this is not possible, prove the correctness of each old continuation after the switch. In the same block or transactions may remain other calls and temporary data.
3. Execute migration and select a new route. Intermediate states are either proven unobservable or described in separate phases. For proxy, registry, or beacon groups, the state includes all served instances. Switching the pointer does not initialize their storage.
4. Close re-initialization, check response, logs, secure slots, save other people's assets and readiness for V2 calls. In case of revert, including in the parental frame, the rules of revert apply. A return from an already used V2 to V1 is a separate edge with proof of applicability to **current** data.

If all keys cannot be listed in a single transaction, three strategies remain.

| Method | What is required to prove |
|---|---|
| Preservation of former cells and expansion | The freshness of new places is derived from the initialization and **each** possible recording of previous versions. |
| Lazy migration | Unified logical reading on the marker. From the first moment, every key that has not yet been moved has a legal value of V2. Any record, including a zero record, marks the transfer and excludes reuse. Obsolete fields don't "come to life" |
| Gradual migration | Explicit version of `Migrating`, a lot of processed keys or a verified cursor, the rule of allowable queries and observations, a monotonous measure of the remaining work, a step budget, the possibility of renewal. For the full end, the terms of inclusion of transactions and completeness of the transfer are indicated. |

For several contracts, either one atomic edge for the version vector has been proven or each allowed mixed composition has been proven. For example, if the V1 token is incompatible with the V2 pool, the intermediate pair must be unattainable. Update of the general library is checked for all its clients. When changing an address, certain requirements relate to identity, permissions, and external links. Other people's records are not automatically transferred.

### Verified ERC-20 example

In [double-pack](examples/tokens/README.md#proxy), the addresses of both implementations are fixed in the runtime proxy. The issue runs only by the proxy constructor. [Migration](Hence/Token/Migration.lean) states that every achievable state of the first version is permissible in the second version. In this profile, only the contract name, token name and symbol change. Scale, issue, balance sheets and permits are maintained. [Launch](Hence/Token/Launch.lean) associates three creations with the initial state, [Audit](Hence/Token/ProxyHistory.lean) associates each call with the states of both specifications and the actual receipt.

[Lifetime.checked](Hence/Token/ProxyScope.lean) allows you to check the location of slots on the final set of the initial owner, the call trail and additional cells of interest. [Lifetime.collision](Hence/Token/ProxyScope.lean) gives you the exact limit of the guarantee. Under the conditions of deployment and direct calls, a violation of the approval entails the match of slot data with the service slot or the match of slots of two different keys from this set. Keccak’s global injectivity is not added to the theory. Protection is valid for a fixed pair of implementations. Replacing one of them requires new proof.

### Authorization of future code

| Profile | Condition of operation of the guarantee |
|---|---|
| Closed graph, basic version | An immutable, verified router has a finite set of allowed transitions. The installation and immutability of the permitted purposes or their re-checking during use are proved. Even the authorized administrator is limited to the graph. |
| Expandable graph with proof verification | The security clearance point in the system itself verifies the proof for the exact pair of versions and policies, including the current world reference. Proof of correctness of bytes of the contract, the link of the testable formula with `Release`, the achievable cost and the absence of a workaround are required. The application of a brief cryptographic proof introduces its premises. This is a separate research phase. |
| External management | The release is checked before sending, but other bytes can technically be installed. The warranty is valid for a specific installation and proven transitions as long as the explicitly stated management policy is implemented. Signature, approval register, and DAO decision are not mathematical proof in themselves. |

In the first profile, you can change versions within the known graph. For as-yet unknown implementations, an indefinite unconditional guarantee for arbitrary choice of an administrator is unattainable. The practical release should show what mechanism is really working.

<a id="generation"></a>
## 6. Code generation and optimization

**The strategy is to check the result of each broadcast.** It is sufficient to prove common lemmas once and to provide proof of their applicability at each issue. Universal correctness of all future compiler variants is not required for the release of one variant.

| Layer | Data data | Results of the verification |
|---|---|---|
| `S` | Simultaneous Equations, Invariants, ABI, and Acceptable Interaction Histories | The specification is solvable in the mandatory field |
| Plan | Total Algorithms over `Nat`, Specific Rounding, Branching, Order of Effects, Control Points, and Continuation | Each plan choice satisfies `S`, including error boundaries, completion, and immutable fields. |
| IR blocks | Parameterized blocks with inputs, outputs and sequels: annotations of ranges, stack, memory, storage accessories, gas and phases | Local block contracts in `F` semantics, returns and errors. Invariants of cycles and measures of completion |
| Related bytes | Specific addresses, offsets, creation code and runtime. Direct assembler, Yul, Vyper and other sources are allowed. | Re-reading finite bytes, proof of path coverage, composition, versions, and `Release D B` |

The plan and IR are optional for the wording of `Release`. You can offer machine bytes at once. A low-level proof can use general theorems regardless of the origin of the program. [Example of the famous block Curve](experiment/ir/Chain.lean) shows lemma reapplication for 36 bytes in a cycle. It is to be linked to the reference machine, the exact gas and the actual premises from the entry.


### How to get proof from bytes

The generator can produce block splits, expected transitions, equalitys, invariants cycles, and proofs. There are two ways to take them. The easiest way is to present the desired type of Lean term. For mass verification of similar blocks, it is advantageous to once prove the theorem about the computable function of checking hints. The scheme of her type looks like

```text
validate D B hints = some goals
  → (∀ g ∈ goals, ValidGoal D B g)
  → Release D B
```

The proof of this implication is responsible for the completeness of the list of conditions. Returning a blank list doesn't certify anything by itself. The original bytes aren't reconstructed by prompts.

1. From the creation entry and each new frame is checked PC 0. First, the real boundaries of the instructions and the allowed `JUMPDEST` are determined with `PUSH` data in mind. The code itself, constants, data and offsets after layout are checked. The property must be proved, its bytes can be read as data.
2. At the starting points of the blocks predicates are given over the state of the machine. For each proven processing **everyone** of its outputs on `F`. This includes an arbitrary dynamic transition target, conditional transition in both directions, stack error, gas, post-call resumption, and revert. An unproven branch stops certification.
3. For cycles and recursion, the invariant preservation, completion in the area of mandatory success and the cost limit are separately checked. Tags and local budgets are proven from the entry. In particular, proof of a formula after a cycle requires proof that the actual code reaches it with the right data.
4. The proof for local effects boils down to a single relation to the world. The composition of calls, the installation of artifacts, the change of versions and the transfer of history are checked. To do this, you can combine independent local theorems with explicit, mutually agreed terms for addresses and other people's records.

First, you should apply the simplification of proven lemmas, `omega` and `grind`. For the Z3 and cvc5, the call is to find a witness, an invariant, or an output that can be restored to the Lean. You need to close **target**, including the correct transition from numbers and words to the solver formula. `unsat` without recovery, unknown certificate step and timeout leave the commitment open. In a nine-formula sample, two explicit lemmas over the `Nat` helped where automatic recovery failed. This is an argument in favor of the [calculus](experiment/amm/Certificates.lean) library. The test did not measure the acceleration of the entire project.

### Optimizer and small edits

You can only compare candidates who meet one approved task. First, the limits of size, cost and correctness apply. Further, the cost of deploying the entire system and the gas are optimized for a coordinated distribution of operations. Separately, the worst ratings, measurements of successful and unsuccessful calls, the size of each contract, and assumptions about the frequency of updates are published. You need the same fork, states, entry points and observations. For a shared library, installation costs are counted once, and the costs of each transition are counted at the call location. There are different solutions for the hot and rare way. Global optimality requires separate proof.

Off-chain verification of proof does not add transactions to the contract. Additional entry checks, error handling, or version storage may require gas. [Past experience.](experiment/ir/README.md), when IR was introduced, managed to save bytes of two builds and get the same costs in 57 transactions and two deployments. This is the result of a specific recomposition.

A theorem with its type, transitive definitions and applicability parameters is cached. The index includes the kernel version, fork, code or parametric fragment, all the assumptions used. Successful cache reading still requires checking the proof in the new target.

| Change of change | What to reuse | What to double-check |
|---|---|---|
| Added a property | All `Release` with the same `D,B` | New proof of `S` and its transfer |
| We've narrowed our clearance. | Bytes and accurate implementation estimates | Incorporating its results into a new tolerance and the existence of the desired solution, the universal properties of a wide set are preserved by the proven inclusion of histories. |
| Expanded security clearance. | Previous implementation while maintaining the requirements of progress | Properties for all added options |
| Changed ABI, Error or Call | Arithmetic Lemmas and Unaffected Agreements | Classification, achievable branches, consumers, gas and specific bytes after layout |
| Changed layout, library or version | Logical properties with an invariable set of histories | Representation, affected clients, input states, data transfer and final binding |

<a id="release"></a>
## 7. Release contents and acceptance criteria

For reproducibility, the output is five parts long, and the format below sets the boundaries of the modules.

| Part part | Contents |
|---|---|
| `problem` | Approved `D`, source and canonical tree DSL, all imports, semantics, fork version, invariants and restrictions on artifact selection |
| `bundle` | Literary bytes, arguments, placement, rules for creating instances, graph addresses and versions, storage and binding scheme. For already deployed dependencies, a method of certifying their code and acceptable state is recorded. |
| `implementation` | The proof of `Release D B` and its closed dependencies: Any conditional warranty has a separate type with visible hypotheses. |
| `properties` | Identity of the specification, list of properties required by the owner, their exact wording and proofs above `S`, transfer rules |
| `admission` | Separately obtained playback result, actual installation parameters and verification of compliance of the transaction being sent. |

The task is fixed before generation. The specific layout and diagram of `bundle` are checked for `problem` admissibility. Independent verification builds a target with both specific inputs. Before sending, you can not silently substitute a new address, reassemble the code, change the arguments or delegate the signature to an untrusted generator. If the premises depend on the changing world, yesterday’s reading of the network does not guarantee them at the time of execution. You need checked immutability, activation verification or an explicit condition.

| Status. | Ground |
|---|---|
| **Full in Model F.** | All obligations are proven for the fixed area of the protocol, without additional hypotheses about the behavior of the code and without unreasonable restrictions on the environment. |
| **Conditional** | Exact implication is proven for the listed assumptions about installation, hashes, external contracts or future management |
| **Unfinished** | There is an open branch, partial semantics without a proven connection, the compliance of the purpose with the release is not checked or there is no mandatory property. |

Only the first status satisfies the requirement of full verification in a given model. The success of the proof and the successful installation are recorded separately. A summary for a person is based on the results of an independent check. The proportion of processed methods and the number of theorems serve as development metrics.

Acceptance tests of the system itself should include replacing the target with a weaker, false initial ratio, skipping the branch in the hints, an extra axiom, changing the byte after checking, substituting the library, losing state during migration and canceling a successful child call. For a modified package, the old confirmation must stop working. Testing these examples complements but does not replace the mathematical theorem.

<a id="example"></a>
## 8. Results from the small example

In the [design](design/Check.lean) catalog there is a model of two versions of the limit registry. In V1, the administrator can set limits to `10²⁴`. In V2, they are fixed and everyone can spend their limit. Both versions show the available remainder. When updating, you need to save the **each** limit and set a zero expense for each address.

| Module | The result |
|---|---|
| [Traces.lean](design/Traces.lean) | General definitions of transition and history. From the initial link and step simulation, all finite histories are included. The universal properties of one and two histories are transferred through this inclusion. |
| [Quota.lean](design/Quota.lean) | A stand-alone `Nat` model with `Valid` and `Carry` conditions. Write on a regular Lean shows semantics without developing macro syntax. |
| [QuotaProperties.lean](design/QuotaProperties.lean) | Only the model is imported. Transfer is permissible and unambiguous for any correct state V1. A counterexample for one `Valid₂` is proved. Available balance of one address immediately before and after an update attempt is the same in any history. |
| [QuotaLayout.lean](design/QuotaLayout.lean) | 256-bit words and slots. `i` key 160-bit width limit stored in `2 + 2i`, flow in `3 + 2i`, version in slot 0. Verified conceivability, division of areas, reading, writing and reserve |
| [QuotaProof.lean](design/QuotaProof.lean) | Implementation on operations with slots. For any request, the step compliance and invariant preservation are proven. For any list of queries there is execution, all histories correspond to the model. A successful update is tantamount to version 1 and an administrator call. |
| [Check.lean](design/Check.lean) | Links both branches. `observedReads` transfers the property to implementation. `migrateFromHistory` covers every achievable V1 state, successful transition, retention of rights, v2 permissibility, immutability of other slots, and failure on any repeated attempt. |

In V1, the limit record saves **in the whole area of future expenditure** zeros, so you just need to change one word of the version to go, you don't need to bypass the bills, so you get a specific benefit from designing storage from the first version.

Verification from the root of the project with Lean version of [lean-toolchain](design/lean-toolchain) and Python 3

```sh
./design/check.sh
```

The script collects modules in the time directory from `--trust=0` and checks for 11 dependencies of `#print axioms` statements. In three separate samples on temporary copies, deleting the administrator check, resetting the switching limit, and crossing the flow and limit areas violated existing proof.

**Boundary of example.** Entry requests have already been typed. `Nat` arithmetic is used between reading and writing. In the example, there is no ABI decoding, execution of EVM instructions, gas, proxy, and intercontract frames. The script is designed for these source codes and does not independently accept untrusted packages. It's a tried-and-true piece of architecture at the storage level.

<a id="status"></a>
## 9. Implementation and verification plan for the existing protocols

| Phase | What's already there? | Completion condition |
|---|---|---|
| Reference and acceptance | [Specialized VM token](experiment/token/VM.lean), [dispatcher](experiment/dispatch/README.md) | One fixed fork, totality of execution for declared inputs, verification of coverage from PC 0 and independent reproduction of closed target. Fast models have a proven compliance with the standard on the tracks used |
| Minimum system | Example from section 8 | Produce a complete `Release` with a verified router, V1, V2 and migration. Build the remainder calculation inline and as a separate library. Verify both against the same model, covering direct calls, arbitrary bytes, static mode, gas, failures and rollback. Measure the difference. |
| [FixedToken](experiment/token/README.md) | Deployment, nine methods and histories assuming `layoutOK`. The interpreter has its own step limits. ABI import and part of the byte binding remain trusted. | Verify ABI import and byte extraction, move to a shared machine, and discharge the storage assumption or mark the result as conditional. |
| [Uniswap V1](experiment/full/README.md) | The AMM model covers 34 methods and empty calldata. It assumes external transfers, LP layout and an environment response model. | Link deployment, actual balances and calls to a factory, token and two pools in one world. Prove interaction rules, reads during swaps, ETH refunds, events and rollback for all inputs. |
| [Curve 3pool](experiment/full/README.md) | Dispatch for 38 methods, common equations for 22 bodies, local proofs for precision and search. Entry conditions for verified blocks remain open at contract level. | Prove the remaining 16 bodies including loops, payouts and liquidity. Check all 38 methods together with deployment and external contracts in one semantics. Move discrete constraints to level `S` and study ideal roots and future users in [protocol properties](experiment/rounding/README.md). |

The first milestone is independent acceptance of a small system with two different library boundaries. This tests composition across code, state and versions. If a block proves difficult to verify, its generator or decomposition can change while the approved behavior stays fixed.

[Previous edition of architecture](ARCHITECTURE.v0.md) is saved for comparison.
