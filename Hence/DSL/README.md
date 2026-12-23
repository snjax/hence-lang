# Contract specifications in Lean

This page covers the [Lean macros](Syntax.lean) in `Hence.DSL.Syntax`. For standalone `.hence` sources use the [language guide](../../docs/language.md). The [Fixed engine](../../docs/fixed.md) has its own Lean syntax and import checks.

Save this example as `Credits.lean` at the repository root.

```lean
import Hence.DSL
open scoped Hence.DSL.Syntax

interface CreditsABI {
  view balanceOf(address): uint256
  send(address, uint256): bool
  event Sent(indexed address, indexed address, uint256)
  error Insufficient(uint256, uint256)
}

contract Credits implements CreditsABI {
  entity Account(owner: address) { balance: UInt }
  const supply = 1000
  invariant sum(Account.balance) = supply

  constructor() {
    let creator = Account(msg.sender)
    creator.balance = supply
  }

  external view balanceOf(user: Account) = user.balance

  external send(to: Account, amount: UInt) {
    let src = Account(msg.sender)
    let available = src.balance
    require available >= amount else Insufficient(available, amount)
    src.balance = ?
    to.balance += amount
    emit Sent(src, to, amount)
    return true
  }
}

#check Credits.checked
```

```sh
lake build Hence.DSL
lake env lean Credits.lean
lake build Hence.DSL.Examples.TokenComplete Hence.DSL.Examples.EndpointChecks
```

`Credits` is the value of Lean type [Contract](Core.lean). The theorem `Credits.checked` establishes `Credits.implementsABI CreditsABI = true` using the [ABI checker](Check.lean). Correctness of transitions, uniqueness of the result, dispatching and execution of specific bytes require separate proofs. `#eval Credits.abi` can be added to view the actual call surface.

## Status and transitions

* `entity Account(owner: address)` specifies objects at the owner's address. `state` sets the total value, `relation limit(Account, Account): UInt` is the stored value for the ordered pair. `limit(owner, spender) = value` captures it as a result. When each value is created, the initial value is zero. The undisturbed values are retained at each transition.
* `external` opens the method through ABI. `transition` specifies an internal group of conditions, effects, and equations. It can be re-used and named via `let`. `msg.sender` refers to the current frame. In making it, it's the creator. In a conventional CALL, it is the direct calling contract or sender, including calling the contract by itself. DELEGATECALL retains the sender of the original frame. The internal transition does not create a new frame.
* `let` gives the meaning of the expression. All local state reads in the transition, including `return`, use the snapshot when entering. To return the enlarged counter, write `let next = count + 1`, `count = next`, `return next`. The order of checks, external calls and events is important. The first mistake stops the execution.
* Changes in one key form [equation](Equations.lean). The base is equal to the initial value, the given value `= value` or the unknown value `= ?`. The final value plus all debits equals the base plus all credits. A debit must fit the base. With an inferred base, the entry balance must also cover the debit. Credits in the same transition cannot fund a debit. Two base assignments for the same key are incompatible, including when the addresses match.
* In `send`, conservation of supply determines the unknown. For distinct accounts the sender keeps `available - amount` and the recipient gains `amount`. On a self-transfer the credit and the unknown refer to the same key, so the balance stays unchanged. The caller still needs sufficient funds. The [token proof](Examples/TokenProof.lean) covers both cases for the same update pattern.
* `invariant each a, a.used <= a.limit` is verified for each 160-bit address. `sum` covers all non-zero values of the field. Invariant is effective after successful creation, upon entry into the method, and upon successful completion. The developer will see the ambiguity or mismatch of the equations when proving the existence and uniqueness of the result. The violation of invariant itself does not give the right to arbitrarily roll back the call.

## General transition for several methods

In the [liquidity example](Examples/Liquidity.lean), the two exchange methods differ in direction, and you can also describe the transfer of units between two reserves.

```lean
contract Inventory {
  state left, right: UInt
  constructor() { left = 100 }

  transition shift(src: storage UInt, dst: storage UInt, amount: UInt) {
    require amount > 0 && amount <= src
    src -= amount
    dst += amount
  }

  external toRight(amount: UInt) = shift(left, right, amount)
  external toLeft(amount: UInt) = shift(right, left, amount)
}
```

Both methods have the same ABI type `uint256` argument. The remaining names are associated when disclosing the transition. For `storage UInt`, the `state` variables and the `storage UInt` parameters transmitted further are suitable. Two such parameters of one transition must indicate different variables. The `let` copy only stores the value. Form `external ... = shift(...)` allows only names. For a computable argument, write a method body with a transition call inside.

The `require a && b else Error()` checks go from left to right like two separate checks with one error. If `a` is false, `b` is not computed. [Tests.](Examples/TransitionChecks.lean) compares the full definitions disclosed, including the order of checks, method signatures, and assignment objectives.

## Numbers, Errors and ABI

`UInt` is an arbitrary nonnegative integer. Addition and multiplication are precise, division is rounded down. In an ordinary method, an undefined subtraction or division, an uncovered debit or a result outside the ABI range causes an empty revert. Use an earlier `require ... else Error(...)` for a typed failure. An undefined invariant or unsatisfied result constraint leaves a proof obligation. After a revert, attempted calls remain in the trace and the transaction discards the frame’s logs.

Use `fits` only when a width limit is part of the protocol. For example, the following rule explicitly rejects products outside the stated range. The EVM word size alone does not require this rule.

```
require fits(uint256, amount * reserve, amount * shares) else TooLarge(amount)
```

Expressions remain in `UInt`. Each should be strictly smaller than `2^256`. Checks go from left to right until the first failure with a common error. One to 16 expressions and widths from `uint8` to `uint256` in 8-bit increments are allowed. For different errors, write a few `require`s. In `.hence`, user definitions called `fits` retain their meaning. [Checking both methods of recording](../../scripts/TestSourceFits.lean) compares the results of the disclosure and parsing and checks the error code at range boundaries.

You can write `let root = boundary t <= x { t*t >= x }` to find the border. Under a monotonous condition, it is the lowest suitable value from 0 to `x`. [Boundary.run_iff](Boundary.lean) provides a summary of the point and its predecessor. In order to apply a rule, the certainty and monotony of the condition are proved. To exist, it is enough to check the upper limit. [Stable](Examples/Stable.lean) has these obligations verified in [StableMath](Examples/StableMath.lean). The implementation can calculate the boundary in any equivalent way.

The `implements` tests a precise variety of methods, including output types and variability. Events and errors are imported from the interface. `interface Extended extends Base { ... }` adds definitions to the existing interface. Without `implements`, signatures are withdrawn from the contract, and events and errors are declared in the contract. `UInt` is coded as `uint256`, `Bool` as `bool`, objects and external targets as `address`. This Lean macro supports one entity type per contract, binary relations, a zero-argument constructor, unique method names, static inputs and at most one output. String results are limited to literals returned by a local `view`. Standalone sources can also use parameterized constructors, as in [Token.hence](../../examples/fixed/Token.hence).

## Linked addresses

Roles in the algorithm can be specified once, and specific addresses can be assigned at assembly, such as a contract reading the balance of a pre-known pool.

```lean
import Hence.DSL.Examples.Interfaces
open scoped Hence.DSL.Syntax
open Hence.DSL.Examples

contract PoolCash {
  endpoint Asset using TokenABI certified Token
  links distinct { pool: address asset: Asset }

  external query() {
    let amount: UInt = call asset.balanceOf(pool)
    return amount
  }
}

link PoolCash nonzero outsideCancunPrecompiles { pool := 256, asset := 30 }
link PoolCash as SecondPool nonzero outsideCancunPrecompiles { pool := 257, asset := 40 }
```

`links` announces named addresses. These values are substituted in expressions and do not occupy space in ABI or storage. In `link`, each field is set exactly once, the order is free. By default, all 160-bit addresses are allowed, including matching ones. Additional conditions may be selected.

* `distinct` in role declarations requires that they have different addresses.
* `nonzero` when linking eliminates zero.
* `outsideCancunPrecompiles` excludes addresses from 1 to 10 inclusively.

Lean `PoolCash.Links` contains fields `pool` and `asset`. `PoolCash.bind` takes this structure and proof of address admissibility. `PoolCash.links` stores selected parameters. Theorems `PoolCash.wiring` and `PoolCash.policy` test the limitations of announcement and deployment. `PoolCash.checked` checks types, `PoolCash.abiChecked` checks the interface, including `implements` compliance, if specified.

`link ... as ...` creates a different description on the same algorithm. [Tests.](../../tests/Links.lean) checks the immutability of ABI and the actual purpose of new addresses. The bytecode certificate of a specific configuration is valid only for it. For other addresses, you need to link them to the code and re-check the bytes.

## External contracts

```lean
endpoint Asset using TokenABI certified Token
endpoint Borrower using BorrowerABI
const asset: Asset = address(30)
```

The target can also be declared as an object with fields, such as `entity Coin(owner: address) using TokenABI certified Token { reserve: UInt }`. The type associates the name of the recipient when disclosing the call with ABI and the obligations for the specific interaction. The announcement of the address itself does not prove any properties of the code installed on it.

| An announcement. | What is required for proof |
| --- | --- |
| `using TokenABI` | Take into account any effects and responses of the external contract. ABI sets the format. |
| `using TokenABI assuming ExactBalance` | The assumption `ExactBalance` is an explicit hypothesis. |
| `using TokenABI certified Token` | Link the address to real bytes and prove the existence and compliance of all outcomes of the `Token` specification. |

For a normal address, you can specify `using ...` right at the call. For the stated purpose, the second ABI selection and mode is prohibited. `let cash: UInt = call asset.balanceOf(lender)` expects a numerical result. `require call asset.transfer(borrower, amount)` awaits `true`. With `false`, the usual check, including the optional `else`, is triggered. A revert of a child frame or an incorrect response format results in an empty revert. External calls are placed unconditionally inside the changing method or constructor, including through internal transitions.

By default, allowed reads during interaction use a single snapshot, reverse recordings are prohibited. In [Flash](Contracts/Flash.lean), the `callback flash.repay(amount: UInt)` declaration reserves an entry for phase `flash`. The `require call borrower.onFlash(amount, fee) during flash` line allows only the borrower in a nonstatic frame to enter `repay` at the time of the call. [Access rules](../../docs/flash-policy.md) closes all the lender's reads. For the phase, the preservation of invariant and the conformance of [modelling](../World/README.md) observations are separately proved.

The [Pools V1](Examples/V1.lean) and [Stable](Examples/Stable.lean) use the `guard transient`. The lock is captured before the first altering external call. As long as it is held, all repeat inputs, including reads, are rejected. In a static frame, the capture attempt completes the execution before handing over control. Pre-capture checks retain the usual errors.

## Where to look for proof

[Semantics](Semantics.lean) separates the calculation of the `Method.execute` plan and the `Contract.admits` ratio, which includes the result, effects, equations, and invariants. `Contract.enter` takes into account the incoming lock, and `Contract.initializes` specifies the creation. [Token](Examples/Token.lean), [Quota](Examples/Quota.lean), [V1](Examples/V1.lean), and [Stable](Examples/Stable.lean) contain the protocol descriptions themselves. [Quota Update](../Upgrade/README.md) shows a separate chain of proof from these definitions to bytes of a particular implementation and proxy.
