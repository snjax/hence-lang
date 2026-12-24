> Archived first draft. See the [current architecture](ARCHITECTURE.md) for the latest requirements.

# Original architecture proposal

The goal is to produce EVM bytecode and a Lean proof about those exact bytes from a concise description of allowed behavior. At the time of this draft, ERC-20 had a [DSL prototype](experiment/FixedToken.lean) and a [bytecode proof](experiment/token/Certified.lean). The general compiler and the remaining sections were proposals.

## Three artifacts

| Artifact | Who's asking? | What's in it? |
|---|---|---|
| S · specification | Engineer and imported libraries | Observable results, prerequisites for success, allowable errors, invariants, assumptions about the environment |
| M. | Generator and LLM | Specific algorithm, rounding, order of effects and calls, ranges of intermediate values |
| B · bytecode | Low-level generator and optimizer | Data representation, stack, memory, storage, ABI, exact bytes of creation and execution |

First, we prove that M satisfies S. Then we prove that B realizes M when the abstract state corresponds to the physical state. The resulting theorem connects B directly to S. This division allows you to change the algorithm without rewriting the specification, and change the tolerance without touching the proof of machine arithmetic.

## Language and Lean

The first option is the built-in language in the Lean 4 files. Macros are cutting down the record. [Lean command handler](https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Elaborators/) allows names and imports, checks types, and builds a typed specification tree. Trees have one definition of meaning in Lean. From it we obtain the relation between the input state, the call, the observed actions, the outcome and the output state. The representation for SMT is derived from the objectives of Lean.

## Communication of objects and ABI

The contract has one source of conduct. In [experiment with ERC-20](experiment/FixedToken.lean), it's block `contract FixedToken implements ABI.Token`. The interface is imported by [JSON ABI](experiment/erc20/abi.json). Arguments are linked by position. The full set of ads, signatures, event and error handling checks Lean. The method table includes only `external` declarations.

`relation limit(Account, Account): Nat` specifies a variable value for a pair of accounts. `transition move(...)` sets limits on the change of state. An internal transition can return a number. With `let x = f(...)`, its limitations are attached once, and `x` can be used in several formulas. On the left side of the assignment, entity fields and relationship values are permissible.

```lean
external transfer(to: Account, value: Nat) {
  let src = Account(msg.sender)
  require src != zero else ERC20InvalidSender(src)
  move(src, to, value)
  return true
}
```

`move` binds the invoices together by the two limitations of `src.balance = ?` and `dst.balance += value`. Invariant `sum(Account.balance) = supply` acts on all methods. [Semantics and an Example of Self-Translation](experiment/README.md#how-to-read-the-specification) shows why an unknown remainder must be a natural number.

### Two Directions of the Same Interface

In Lean, every public type has a mathematical type, a type in ABI, and a relationship between values. Here, `σ` represents the state of a particular instance of a contract, and `w` represents the already decoded value of ABI.

```text
Rep Account σ w a  ⇔  a ∈ σ.accounts ∧ a.owner = w
Rep Nat     σ w n  ⇔  w.toNat = n
```

FixedToken has exactly one logical account for each address. The address serves as the key. When created, all fields and relationships are read as zeros. The zero state also provides the basis of constructor equations, including for unmentioned keys. A missing constructor is equivalent to a blank one. After the restrictions are applied, the invariant must be implemented. In subsequent calls, all unmentioned values are retained. [General Lean theorems](experiment/ProtocolCore.lean) covers arbitrary keys. Physically initializing all addresses is not required.

For another project with partial search, you need to set the behavior in the absence of the object. An arbitrary argument like an address does not become an account. The role specifies the type of a particular parameter. The regular JSON ABI loses role types, so when it is imported, the missing links to the model are set once in the adapter.

At the entry, you need to prove the unambiguous allowance of the link or the intended error. At the exit, you need to prove the conceivability of the value. For example, from the boundary between total emission and non-negative, it can be deduced that the balance is placed in uint256. Silent truncation is forbidden. Local arithmetic remains mathematical.

| Public announcement | Obligation for bytecode |
|---|---|
| `transfer` | `0xa9059cbb` selector, `(address,uint256)` input, address allowance in the Account of the current instance, result ABI bool |
| `balanceOf` | Selector `0x70a08231`, input `(address)`, result ABI uint256. No change is proved with the usual incoming CALL. |
| `Transfer` | topic0 is equal to keccak256 from `Transfer(address,address,uint256)`. The following two topics encode the owners' addresses, the data is the sum of the data. |
| `ERC20InsufficientBalance` | REVERT data starts with `0xe450d38c`, followed by address, available balance and required amount |

Selectors and field locations follow from [rule ABI](https://docs.soliditylang.org/en/latest/abi-spec.html). The error signature is taken from [ERC-6093](https://eips.ethereum.org/EIPS/eip-6093). For events, the compliance of the log with mathematical values is checked. Reversibility of all fields is not required, since some indexed values are represented only by a hash.

For outbound calls in the future, we're going to suggest a typed `asset: Token` link, let the contract address be `asset.address` and `recipient` be the owner's address in his account system, and the call fragments look like this.

```text
let amount = asset.balanceOf(this.address)
let ok = asset.transfer(recipient, value)
```

The first call is STATICCALL, the second is CALL. The client is handing over the keys. Objects are allowed in the state of the recipient. The route checks the destination address, type of call, value, calldata, allowable enclosed calls, return or revert. Calling yourself externally through the `this.transfer(...)` creates a new context. A local reference to a mathematical definition does not have ABI.

A successful false return, a known error, an arbitrary revert, and an incorrect response are different outcomes. The [ERC-20](https://eips.ethereum.org/EIPS/eip-20) is clearly a false one to consider. Recognition of the error data does not identify its source. The interface defines the format of the observation. Guarantees of changing someone else’s balance sheets require a separate specification of conduct and proof or an explicit assumption about the contract being called.

### Semantics of the action body

* `let` refers to the input value of a field or reference to an object, and this binding does not require a separate EVM cell.
* `=` selects a base, `= ?` leaves it unknown. `+=` and `-=` for a single cell are summed up in a single equation. The same rule applies for matching accounts.
* For local effects, there is a rule of saving all other fields, and allowed changes in external calls are described separately.
* The creation and the call have different contexts. Each nested call has its own context, including the external call of itself. The internal function inherits the current context.

Invariant can be involved in determining the outcome. Therefore, we separately prove that there is a solution at the allowed entry points. It's the only token. If the conditions contradict each other, the obligation will remain unproven. The generator is forbidden to hide the contradiction by arbitrary revert.

## How to set accuracy

Let z be the observable result and u be the point on the ideal surface. In this draft, it is proposed to consider the relative error from the ideal value. For all coordinates and related equations, a single witness u is needed.

```text
∃ u,  F(u) = D  ∧  ∀ i, |z[i] − u[i]| ≤ δ[i] + ε[i] · |u[i]|
```

The exact coordinates have both tolerances zero. The balance equation, payouts, minimum allowable output and rounding direction are set separately. Otherwise, the optimizer will be able to choose any economically permissible edge of the interval according to the formula. If the tolerance refers to a single exchange, maintaining the global error boundary after a series of exchanges requires a separate theorem.

In [3pool specification](experiment/full/Spec.lean), `δ = 4` normalized units and `ε = 10⁻¹⁸` are selected for the output reserve. Input and third reserves are accurate. There are two different evidences. [Two-point checks](experiment/full/Path.lean) allows you to take the result of Newton's method, if it passes the test, and roll back the calculation when the boundaries are violated. [A separate binary search module](experiment/full/Solution.lean) is guaranteed to return the acceptable result to [given](experiment/full/Reachable.lean). For it, [dismissal](experiment/full/Ideal.lean) is obtained from the ideal curve through the initial reserves. The cost and limitations of both implementations are listed in [report](experiment/full/README.md).

In [pool-like](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/PoolRounding.lean), the exact x > 0 and the number of shares s are given. The ideal reserve is s²/x. For rounding up with an absolute tolerance δ, the requirement is equivalent.

```text
s² ≤ x · y ≤ s² + x · δ
```

At δ = 1, both `ceil(s²/x)` and `floor(s²/x) + 1` are suitable. For x = 2, s = 2, the second option leaves 3 instead of the exact 2. A strict error boundary of <1 excludes it. This example concerns one co-ordinate of a contingent pool without fee. He doesn't model the whole protocol.

## Generation and optimization

In [intermediate-layer](experiment/ir/README.md), a portion of this circuit is tested for the Uniswap V1 and Curve 3pool. The selected algorithm specifies the calculation and the continuation that receives its result. The lower-level block sets the stack change and exit address when an error occurs. [Rule of composition](experiment/ir/Blocks.lean) allows you to once prove the behavior of the machine unit for arbitrary continuation. [Example in Curve](experiment/ir/Chain.lean) relates this rule to specific 36 bytes within the loop. At the protocol level, [price-rule](experiment/ir/Rules.lean) is equally applicable to exchanges in a single pool and to the first step of a route.

The plan generator uses already optimized inputs Yul and Vyper. Lean collects code from the plans and [testify](experiment/ir/Images.lean) of the four images from the previously optimized versions. The cost has been maintained. The general theorem is limited by the completeness of the external effects model and the requirements for accuracy. In particular, [verified quote Curve](experiment/ir/Skew.lean) excludes a unit tolerance for any total of `D` for two points.

1. The library offers implementations and proven lemmas for typical operations, such as rounding a particular work. The generator substitutes parameters. LLM offers options for the remaining purposes and their proof.
2. The executable plan M contains named time values, branching, and clearly ordered effects. Pure calculations can be rearranged within proven dependencies. External calls require a separate rationale for order.
3. For the first generator, [Blanc](https://github.com/skbaek/blanc) is offered on top of [Jaune](https://github.com/skbaek/jaune). Blanc has a structured record of low-level programs and a theorem about the relationship between the execution of supported programs and the received bytes. Comparing our model to Blanc, completing, making mistakes and creating a contract requires proof. [The boundaries of the model](https://github.com/skbaek/blanc/blob/main/SECURITY.md) is part of the final theorem.
4. [Yul](https://docs.soliditylang.org/en/latest/yul.html) and the fixed version of solc provide alternate bytes for comparison, and in this way, we check the compilation result, and for each candidate, bytes are important after all the optimizations, substitutions and linking.
5. Cheap checks and measurements discard weak options. From candidates with full proof, choose the best according to the declared metric. To minimize the number of executed instructions, we record scenarios and their weights, separately show gas, the worst case within the specified limits and the size of the code. A minimum of proven options does not guarantee a global optimum.

For Curve, the library’s main job is to prove the root approximation boundaries, the range of all intermediate values, and the number of iterations. A proven estimate of the remainder of the equation can be used if the required coordinate error is derived from it. A small balance does not give such an estimate by itself.

## What to check

Let R link the abstract state a to the world EVM w. For each valid input and each allowed history of external contract responses, the following results are required.

| Properties. | Obligation |
|---|---|
| Beginning | After successful creation, the right bytes and parameters are set, R and initial invariants are executed. |
| Specification | Each allowed transition saves declared invariants. At the inputs, with mandatory success, there is a valid result. |
| Implementation | The algorithm that you select returns that result, and you've proven accuracy, completion, value boundaries, mathematical operations matching machine operations. |
| External boundary | For precise bytes, scheduling, decoding, result encoding, logs, error data, revert and saving the remaining fields have been proven. |
| Progress | When success is required and assumptions about external responses are fulfilled, there is a reasonable boundary of gas at which the call is successfully completed. |

The last clause excludes a program that always fails or exhausts the gas. For example, [EquiVM](https://github.com/argotorg/EquiVM) offers a useful example of higher-level bytecode communication, including contract creation. In the ERC-20 theorem described therein, the behavior of the specification is not limited when the gas is exhausted. One such theorem is not enough for progress. For the final check, you should choose one model EVM and fix its version and fork.

During the control transfer outside, we check the permissible observations for enclosed calls, including reads. For example, you can require that all available quotes during a particular exchange correspond to one agreed state of reserves and shares, or explicitly give a revert. Individual results of individual reads can be correct and contradict each other. The model should cover the entire permitted observational history. Assumptions about the behavior of the external token, the available gas and the absence of collisions of the used storage keys are indicated in the conditions, if the proof depends on them.

### Decisives

* Z3 is proposed to be used for quick screening of candidates and testing of small formulas. The counterexample found is reproduced on the original model. [Export of Z3 proof to Lean](https://github.com/Z3Prover/z3/blob/master/lean/README.md) covers part of the rules so far.
* [Lean-SMT](https://github.com/ufmg-smite/lean-smt) translates the target to SMT and restores the cvc5 proof to Lean. This is especially useful for linear arithmetic and uninterpreted functions. For bit vectors, support is experimental. The remaining targets should be closed separately.
* Division, nonlinear invariants, and rounding errors are advantageously carried out in the parametric lemmas of the library. For the end words, we separately check the compliance with mathematics, including cases where the intermediate product requires more than 256 bits.

The generator is given a fixed approval. When receiving, we verify the statement itself, bytes, hypotheses, dependencies and [proof-of-fact](https://lean-lang.org/doc/reference/latest/ValidatingProofs/). One unsat answer is not enough. A timeout or unknown leaves the target open. The user should see the expanded specification and assumptions, as the Lean kernel checks the resulting formula.

## Rebuild

Keep the dependency graph of individual definitions and theorems. For each node, take into account its normalized statement, assumptions, definitions used, and tool versions. Bytes, ABI, storage layout and fork are included depending on the output.

1. Compare specifications after import disclosures, infer changes in inputs, mandatory success, permitted outcomes, and observations.
2. Check to see if the new requirement follows from the old one. For example, for the old inputs and the permanent obligatory success, it is sufficient to include the old set of results in the new. Save the previous bytes and make proof.
3. If you don't turn on, check the old M under the new conditions. A stronger lemma about the algorithm may already be in the library. At new valid inputs, check the coverage and the boundaries of arithmetic.
4. Change only the affected implementation, if necessary. After a new link, re-link the proof to the exact bytes of the entire contract. Selector edits and layouts can affect many functions. To update with state preservation, you need to prove the compatibility of storage or correct migration.
5. Separate re-optimization modes. Expanding the security clearance gives you new capabilities, although the old bytecode may already fit. The new proof alone doesn't change anything in the expanded contract.

## First inspection of the project

In [PoolRounding.lean](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/PoolRounding.lean), seven rounding theorems have been tested. From the root of the project on Lean, 4.36.0, it is enough to run `lean examples/PoolRounding.lean`. No external packages are needed. The example does not measure the speed of SMT or rebuild.

The next experiment is to repeat the [token declaration to bytes](experiment/token/README.md) path to calculate a quote with two rounding options. Compare the time of full and repeated verification, the number of newly constructed proof, the instructions executed and the gas in the same scenarios. Interactions between multiple contracts will require a separate experiment with nested calls.
