# Language reference

This reference has one place for every rule of the language. If you are new to Hence, begin with [your first contract](../index.md) and the [tour](../tour.md).

| Page | What it describes |
| --- | --- |
| [Source files](source.md) | Characters, comments, names, numbers and texts, imports, the grammar |
| [Types](types.md) | The values of each type, and what converts into what |
| [Expressions](expressions.md) | Operators and their order, conditions, formulas, `caller`, `now` and `paid`, and when an expression has no value |
| [Contracts and state](state.md) | Fields, records, tables, the constructor, `extends` |
| [Invariants](invariants.md) | What holds after every call |
| [Methods](methods.md) | Statements, results, shared statements, plain ether |
| [Unknown values](unknowns.md) | `?`, `min ?` and `max ?`: state which value you want, and not how to find it |
| [Calls to other contracts](calls.md) | Tokens, ether, reentry, contracts that you trust and contracts that are proved, creation |
| [ABI](abi.md) | Signatures, views, events, errors, and how each value travels |
| [When a call reverts](reverts.md) | All reasons, their order, the data, and the gas |
| [Upgrades](upgrades.md) | A second version with the storage of the first one |

[Index of messages](../messages.md) explains what the reader, the compiler and the verifier say. Rules that should follow from a contract are not a part of the language of contracts. They stand in files of their own, see [Checking a specification](../checking/index.md).

## Terms

| Term | What it means here |
| --- | --- |
| Field | A value that the contract stores, declared behind [`state`](state.md#fields) or inside of an `entity` |
| Record | What an [`entity`](state.md#records) holds for one key, such as the balance and the points of one address |
| Endpoint | An address behind which the contract expects [another contract](calls.md#interfaces-and-endpoints) |
| Unknown | A value that you describe by a condition, and that [the build finds](unknowns.md) |
| Debit | `x -= n`. What the field had before the call [has to cover it](methods.md#change-a-field) |
| Package | The folder that [`hence build`](../cli.md#the-files-of-a-package) writes, with the bytecode, the interface, the source, and hints for the proof |
| Certificate | The [theorem](../trust.md#what-the-theorem-says) that the bytecode of a package does what its source says. `hence build` proves it, and `hence verify` proves it again without trusting the package |
| Report | What `hence build` and `hence verify` print: the gas and the reasons to revert of each method, and what the certificate depends on |

The [index of words](../words.md) also has those that you may know from Solidity or Go, and [Limits](../limits.md) says what cannot be written or proved yet.

## A specification and its meaning

A source of Hence is a specification. For every state, every caller and every argument, it says whether a call succeeds, what the new state is, what the caller gets, which events are logged and which other contracts are called. How the bytecode gets there is not a part of it.

This meaning is written down in Lean, in a few hundred lines. The certificate of a package is a theorem about this meaning and the bytes of the package. So each section of this reference ends with a line that names the place in Lean:

> Meaning: [`Expr.eval`](../../Hence/Core/Spec/Meaning.lean)

You don't need Lean to read the reference. If the text and this place ever say different things, the certificate follows Lean, and the text has a mistake that we want to hear about.

[What you have to trust](../trust.md) says what else a certificate depends on.

## Three results of a call

A specification gives every call one of three results:

* **It succeeds** with a new state, values and events.
* **It reverts.** Then nothing changes. [When a call reverts](reverts.md) lists every reason.
* **The specification has no answer.** For example, a call would break an invariant, or an unknown has two solutions. Such a source is refused. No verified contract has a call without an answer.

Calls to other contracts can stand between the beginning of a method and its result.

Meaning: [`Flow`](../../Hence/Core/Spec/Flow.lean), where the third result is `stuck`.

## Words

These words belong to the language and cannot be names:

| Word | Page |
| --- | --- |
| `abi` | [ABI](abi.md) |
| `call`, `create`, `during`, `endpoint`, `interface`, `send` | [Calls to other contracts](calls.md) |
| `caller`, `paid`, `now`, `self`, `zero`, `true`, `false`, `const`, `curve`, `function`, `if`, `then`, `else`, `in` | [Expressions](expressions.md) |
| `constructor`, `contract`, `entity`, `relation`, `state` | [Contracts and state](state.md) |
| `each` | [Methods](methods.md#repeat-for-a-finite-set) and [Invariants](invariants.md) |
| `emit`, `external`, `let`, `payable`, `receive`, `require`, `return`, `transition`, `view`, `where` | [Methods](methods.md) |
| `enum` | [Types](types.md) |
| `error`, `event`, `indexed` | [ABI](abi.md) |
| `except` | [Upgrades](upgrades.md) and [Properties](../checking/properties.md) |
| `invariant` | [Invariants](invariants.md) |

These words have a meaning in one place, and are free as names everywhere else:

| Word | Where it has a meaning |
| --- | --- |
| `import` | At the top of a [file](source.md) |
| `extends` | Behind the name of a [contract](state.md#take-over-another-contract) |
| `min`, `max` | In front of a `?`, for [unknown values](unknowns.md) |
| `sum`, `product` | In front of a name and `in`, in [expressions](expressions.md). `sum(` also in [invariants](invariants.md) |
| `nondecreasing` | In [invariants](invariants.md) |
| `pay`, `of`, `from`, `to`, `value`, `with`, `gas` | In [calls and payments](calls.md) |
| `invalid` | Behind [`else`](methods.md#conditions), for code that exists already |
| `its`, `reason` | Behind `else` at a [call](calls.md#call-a-method), for code that exists already |
| `any` | Behind [`during`](calls.md#while-a-call-is-running) and [`receive`](methods.md#plain-ether) |
| `decodes`, `short`, `wide`, `answers` | In a contract for [code that exists already](../existing-code.md) |
| `using`, `assumed`, `certified`, `assumption` | In front of or behind the name of an [`endpoint`](calls.md) |
| `as` | In the [`abi` section](abi.md#another-name-outside) |
| `property` | In a file of [properties](../checking/properties.md) |
| `upgradeable`, `by`, `upgrade` | In a contract with [upgrades](upgrades.md) |

No declaration can have the name of a type, such as `address` or `uint8`, and `_` stands for a [result that nobody needs](methods.md#names-for-values).

Some of the words above are not quite free. Only methods, parameters, names behind `let` and the fields of a record can be called `sum` or `nondecreasing`, nothing else that a contract declares. `value`, `from`, `to`, `of` and `with` cannot be names of a `transition`.

Meaning: [`reserved`](../../Hence/Core/Spec/Parse.lean) has the words that cannot be names.
