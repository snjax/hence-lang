# Limits

What you cannot write, how large things can be, and which correct contracts Hence refuses. A limit never makes a certificate wrong: a contract beyond it is refused, or the build ends without an answer.

## What you cannot write

`hence build` refuses these at once and names the line, and `hence explain` finds most of them already. The [index of messages](messages.md) has an example for each message.

| Not in the language | What you can do |
| --- | --- |
| A hash, `abi.encode`, the check of a signature, and so a `permit` | [Ask another contract](reference/calls.md) |
| The number of the block, the chain, `tx.origin`, the gas that is left | For a time there is [`now`](reference/expressions.md#time) |
| Bit operations | `a / 2^k` moves to the right, `a * 2^k` to the left, and `a % 2^k` keeps the lowest `k` bits |
| Numbers with a sign or a fraction | Two fields, or a unit such as 10^18 for one. In the ABI a number can [travel as `int256`](reference/abi.md#how-values-travel) |
| Loops, and statements that run over all records | A [condition on the result](reference/unknowns.md), `each` over a [fixed set](reference/methods.md#repeat-for-a-finite-set), or a method with which [each person claims](from-solidity.md#loops-and-lists) |
| A call that may fail while yours goes on | Every failure of a call reverts yours. Move such a call into a method of its own |
| `bytes`, a list whose length the caller chooses, a list of texts | [`bytes32`, `String[n]` and lists of fixed length](reference/types.md) |
| A text in an event, an error, a call to another contract or `create`, and in a contract with [upgrades](reference/upgrades.md) | An event can carry a number or a `bytes32` for it |
| A list member chosen by a value of the call, `list[i]` | [One value for each member of an `enum`](reference/types.md#one-value-for-each-member) |
| A constructor that calls, pays or creates | A method that [works only once](reference/state.md#constructor) |
| `delegatecall`, `selfdestruct`, assembly, and a `fallback` that reads the calldata | [Upgrades](reference/upgrades.md) cover the usual reason for `delegatecall`, and [`receive any()`](reference/methods.md#plain-ether) answers a call that names no method |

One form is accepted and can surprise you: `return Player(a)` returns [the key of the record](reference/state.md#records) and not its fields. Return the fields that you need, as in `return (Player(a).points, Player(a).level)`.

An [invariant](reference/invariants.md) or a [property](checking/properties.md) cannot speak about:

* **the ether of the contract,** except that it [covers what the contract owes](reference/invariants.md#the-ether-that-the-contract-owes), `held <= self.balance`. A property and a contract with upgrades cannot say this,
* **the balance of a token,** or any other answer of another contract,
* **the current call,** such as its result or its caller. A rule about it is a `require`,
* **two records at a time.** A field between them often helps, or a [sum over a part of the records](reference/invariants.md#the-sum-over-a-part-of-the-records).

## Sizes

| What | At most | Beyond it |
| --- | --- | --- |
| Code of one contract, together with the code of those that it creates | 24,576 bytes, the limit of the EVM | Build with [`--library`](cli.md#build-a-package), or divide the contract |
| Gas of one method, together with 40 gas for each byte of its longest arguments | 16,777,216 | [`--block-gas-limit`](cli.md#build-a-package) |
| [Cases of one method](reference/reverts.md#methods-with-many-cases) | 1,024 | Handle fewer people in one call |
| A number in the storage or in the ABI | 256 bits | The call [reverts](reference/types.md#numbers) |
| A number in the middle of a calculation | 2,048 bits, a divisor often only 512 | State a limit above the line |
| A text in the storage | 992 bytes | Take two arguments, and store them in two fields |
| A record | 32 words | A second `entity` with the same key |
| A list | 256 members | |
| Values of an event that are `indexed` | 3 | |
| Declarations of a contract | 1,023 | |
| Names in one declaration | 64 | Write a second one |
| `let` lines in a [`curve`](reference/unknowns.md#curves) | 63 | |
| Contracts in a file and its imports | 63 | |
| Versions of a contract with [upgrades](reference/upgrades.md#limits) | 2 | |

## Correct contracts that are refused

For some correct contracts this version has no proof. The build then ends with an open condition, or without an answer. Neither says that the contract is wrong, and neither says that it is right.

* **A pool of several assets that promises the value of a share.** This is the largest gap. [What was tried](beta.md#how-general-the-engine-is).
* **Quotients of numbers without a limit.** One more `require` or `invariant` often helps. The [table of forms](troubleshooting.md#a-correct-contract-is-refused) shows where to put it.
* **Many branches, or many people paid in one call.** Near the 1,024 cases a proof can take more than an hour.
* **A search below an open call.** After a call with [`during`](reference/calls.md#while-a-call-is-running) a method cannot search for a root with a loop. Compute the value above the call.
* **The root of an argument in a constructor.** Take the root as a second argument, and require that it is the right one.

[When a condition of the proof is open](troubleshooting.md#a-condition-of-the-proof-is-open) shows how to tell a mistake from a missing proof.
