# A constructor that creates another contract

A study of 24 December 2026. Nothing of it is built. Today the compiler refuses such a constructor and names the line. The examples are [CreatedAtOnce](../tests/core/unseen/causes/CreatedAtOnce.hence) and [Council](../tests/core/unseen/third/Council.hence).

## Recommendation

Leave it out of the beta. It changes definitions that the theorem of every certificate uses, and there is a short way around it: create the contract in a method that works only once.

```
external open() {
  require treasury == zero else "open already"
  treasury = create Treasury(self)
}
```

With these lines in place of the creation in the constructor, Council verifies completely in 132 s. So the constructor is the only thing that stops it. Anybody can call `open`, but only once and with the same effect. If the arguments matter, the method also has to test the caller. Until the call, the contract exists without its treasury, and its other methods have to allow for that.

## What it needs

**Language: nothing.** The reader accepts `create` in a constructor, and `Spec.create` already gives it the meaning that it has in a method. If the creation fails, the constructor reverts.

**Compiler: about 100 lines.**

- The code of the created contract has to stand between the runtime code and the arguments. Today it is the tail of the runtime code and is found by its distance from the end, but behind creation code stand arguments of any length. If no method creates the contract, its code should not be a part of the runtime code at all.
- `CREATE` reads that code from memory address 0, and a constructor keeps its arguments from byte 256 on. They have to move behind the longest created contract.

**Theorem: 750 to 1,000 lines in `Hence/Core/Sound`.** This is the main part.

- `birth` runs a constructor on the machine without `CREATE`. It has to use the one of `LocalCreate`, as methods do.
- `Begins`, `Settles` and `Reached.born` say that a constructor asks nobody. They have to include the answers of the creations.
- In an open world, `Steps.create` adds one contract to ours. It has to add the created ones too and record how they were created. The proofs about histories, about the exact machine and about the probability of a collision follow this rule.

Two things stay simple. The constructor of a created contract cannot call anybody, so nothing can call back during the creation, and the storage of the creator does not change meanwhile. The gas bound of a creation already counts what the constructors of created contracts use.

**Checker: 400 to 600 lines in `Hence/Core/Exec`.** `checkInit` accepts only paths without a call or a creation. The rules for `CREATE` in a method exist (`Create.lean`, `Make.lean`) and have to be carried over to creation code.

**Tests: about 200 lines.** The search for a successful creation, the replay on Anvil, a second example, and altered bytecode that must fail: other arguments, a failed creation that is ignored, another address in the storage.

## What stays impossible

A contract that creates others in its constructor could still not be created by a verified contract. `CREATE` runs the inner constructor on a small interpreter that has no `CREATE` itself. Lifting this limit too would need a machine that can nest creations, which is a larger change.

## Estimate

1,500 to 2,000 lines, or four to six hours of one stream, and then a reading by the audit stream. The basis is the same work for methods: from c705e94b to 763a3dc4, including e50e88b3, the commits span nine hours of 23 December and add about 3,200 lines. The line counts above are estimates and not measured.

The risk is larger than the work. The changed definitions stand in the statement of every certificate, so all milestones have to be proved again.
