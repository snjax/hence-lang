# Checking a specification

A certificate says that the bytecode does what the source says. It does not say that the source is what you want. **Is this vault worth attacking? Can everybody get their money out? Does a trade ever lower the value of a share?** These are questions about the specification, and this part of the documentation is about answering them.

Nothing here is needed to write, build or verify a contract. `hence build` and `hence verify` never ask for it.

| Question | Tool |
| --- | --- |
| Does this rule hold in every state that the contract can reach? | A [`property`](properties.md) and `hence prove` |
| Which calls lead to a state that breaks my rule? | The same command shows them if it finds some |
| Can somebody gain at the cost of others, over many calls? | A [theorem](theorems.md) about whole histories and `hence theorem` |

An invariant looks the same as a property, but it has another task. It is a part of the contract: it can determine [unknown values](../reference/unknowns.md), and the build refuses a contract that breaks it. Write an [invariant](../reference/invariants.md) for what the contract promises, and a property for what you expect to follow from it.
