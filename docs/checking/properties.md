# Properties

A `property` states what should follow from a contract. It stands in a file of its own that imports the contract, and it changes nothing there: it never determines a `?` and never makes a call fail.

```hence verified file=examples/auto/Rules.hence
import "ShareLedger.hence"

property FairPrice of ShareLedger {
  nondecreasing(assets / issued)
}

property Backed of ShareLedger {
  each member: Member, member.units <= issued
}
```

`hence prove FILE.hence` proves it from the specification alone, without any bytecode. So you can try a rule before you build anything.

A property holds one or more claims, in the same forms as an [invariant](../reference/invariants.md). A file can have several properties, also of different contracts.

## What is proved

A proved claim holds

* right after the constructor;
* after every change that a method stores, whoever calls it, whatever other contracts answer, and in every state that the invariants and the property allow;
* before a call with [`during`](../reference/calls.md), for the state that the method stores there, and for every entry that arrives during that call.

`nondecreasing(a / b)` holds for every single one of these changes, compared with the state just before it. The states between two statements of a method are not covered. Nobody can see them, because [all changes happen at once](../reference/methods.md#all-changes-happen-at-once).

Lean checks the proof in its kernel, except for answers of Z3 or cvc5 and results of compiled code. The report counts them, and `--json` names them under `solvers` and `native`. The step from the text of the file to the specification always runs as compiled code, and the parser is trusted.

Meaning: [`Claimed`](../../Hence/Core/Spec/Property.lean) says that the claims hold in a state, and [`Proved`](../../Hence/Core/Spec/Prove.lean) is the theorem.

## What a proof from the source does not say

The proof says something about a contract only together with a verified package. Alone it does not show that the contract can exist. If the conditions of the constructor contradict each other, as in `require n > 5 && n < 3`, there is no state to look at, and every claim is proved.

The proof also leaves out each call that would break an invariant, since the specification gives it no result.

The compiler refuses both contracts. Without `--package` the command repeats this under its results, and with `--json` in the field `limits`.

## For the bytecode

With `--package PACKAGE` the property is also stated for the bytecode of a package that `hence build` made. The command verifies the package again and joins both results in one theorem: the claims hold for the state in the storage of the deployed contract, after its creation, before and after every transaction, and whenever a transaction to another contract calls it.

The conditions are those of the certificate itself, including its bound on colliding hashes. The contract has to be the same in both. A package that was built with `--clock N` needs the same option here, and then the claims hold as long as block times are below 2^N seconds.

The contract cannot yet create others, use a `certified` one or have assumptions about others. Its properties can still be proved from the source alone.

## If the proof fails

The report names the method. If it finds numbers and calls that break the claim, it prints both:

```text
Reversed of ShareLedger: open
  nondecreasing(issued / assets)
    fails in mint(uint256,uint256), ShareLedger.hence, line 24
      caller = 0, n = 1, limit = 1, due = 1
      issued 2 → 3, assets 1 → 2, Member.units[caller] 0 → 1
      these calls break it: constructor() by caller 3; then mint(2167613558, 1000000000000000001) by caller 4
```

The search looks at every method and shows each example that it finds. If there is one, the longer proofs do not start, so a method that is not listed can break the claim too.

**`fails` means that calls from the constructor on break the claim.** They are tried at random for a few seconds, and they start from a state of their own, so their numbers differ from those above.

Without such calls the claim can be true or false. The proof looks at one call at a time, and it knows about the state before the call only what the invariants and the property say. So it can be that no calls lead to the numbers of the report:

```text
Held of Deals: open
  sum(Deal.amount) == held
    is not proved in open(uint256), Deals.hence, line 8. One call would break it from this state, but no calls from the constructor on were found that do
      caller = 0, n = 0
      held 1, Deal.amount[count] 1 → 0, count 0 → 1
```

Here a deal has an amount although the counter has not reached its number. If your contract cannot get into such a state, add that fact as another claim of the property. With `each d: Deal, count > d || d.amount == 0` this one is proved.

## Leave out a method

`nondecreasing(assets / issued) except (spoil)` leaves out the changes that the method `spoil` makes. The report always prints the exceptions with the claim. With `--package`, the theorem about the bytecode says nothing about single changes for such a claim. The proof from the source does.

The report also lists the assumptions about other contracts that the proof needed.

Meaning: [`Claim.except`](../../Hence/Core/Spec/Syntax.lean) and [`Kept`](../../Hence/Core/Spec/Property.lean).
