# Troubleshooting

Start with the first error, since later ones often follow from it. The exit code is 3 if a source or a package was rejected, 2 for wrong options and 1 for any other error.

## The source or the package is rejected

```text
Rejected  source
    line 2: expected :
```

| Message | Meaning |
| --- | --- |
| `Rejected  source` | The source has an error, or the package was built from a different source. Even a space counts |
| `Rejected  condition` | A condition of the proof is open. The report shows it with the method, the line and the facts that were known. See [below](#a-condition-of-the-proof-is-open) |
| `Rejected  gas` | No bound was proved, or a method needs more gas than a transaction can have |
| `Rejected  unrepresentable` | A number can outgrow the storage or the word that holds it. The report shows calls that lead there. If it says `cannot schedule the stack` instead, see [below](#cannot-schedule-the-stack) |
| `Rejected  unsupported` | The engine cannot compile this yet. The message says what, and the [language page](core-language.md) has the reasons |
| `Rejected  callee` | The package of another contract is missing or was refused. Pass `--callee SOURCE PACKAGE`. If it was built from another contract of the same name, build it again from the one in your source |
| `Rejected  bytes` or `hints` | The files in the package do not belong together. Do not deploy it |
| `Rejected  layout` | It was not proved that the storage layout keeps all values apart |
| `Rejected  example` | No creation of the contract is known to succeed. Name one with `--example` |

`a search with ? cannot stand inside of an expression` means that `min ?` or `max ?` is a part of something larger, as in `1 + max ? { ... }`. It needs [a name of its own](core-language.md#unknown-values), and the expression then uses the name.

## A condition of the proof is open

An open condition does not show that the contract is wrong. If the search found numbers that break the condition, the report shows them. Take the [vault](core-language.md#a-vault) and let `deposit` round in the wrong direction, with `min ?` and `>=`:

```text
Rejected  condition
  deposit(uint256), line 23, success 2.7
    The call can break the invariant in line 13: nondecreasing((assets + 1) / (supply + 1))
    For example with
      amount = 1, caller = 0
      supply 0 → 1, assets 1 → 2, Holder.shares[caller] 0 → 1
    The search tried some facts on samples only, so check these numbers before you rely on them
    This is open in the proof:
    (s "assets" [] + 1) *
          ((word_5 + word_2) % 1157…9936 + 1) ≤
        ((amount + word_7) % 1157…9936 + 1) *
          (s "supply" [] + 1)
```

Before the call the price of a share is 2, and after it 3/2. A field that keeps its value is only shown if the invariant reads it. Each number of an argument that is a list has the name `to[?]`, because the report does not know its place in the list.

The last lines are the condition as the proof has it. `s "assets" []` is the field `assets` before the call, and `s "Holder.shares" [sender]` the entry of the caller. A `word_5` is a word that the bytecode has read or computed, and the facts below the condition say which one. The long number, here shortened, is 2^256.

If the report shows no numbers, it says `It is not proved that the call keeps the invariant`. Then the invariant can be false or too hard for the proof. To find out, copy the source, take this invariant out of the copy, and state it as a [property](core-language.md#properties) of the copy:

```hence
import "Copy.hence"

property Price of Vault {
  nondecreasing((assets + 1) / (supply + 1))
}
```

If `hence prove` proves the property, the source is right in this point, and only the proof about the bytecode is missing.

Some invariants hold already because of the others and the methods. Three kinds of them are known that the build refuses for now. If no other proof needs the invariant, you can leave it out. Otherwise:

| Refused for now | What verifies |
| --- | --- |
| `released <= totals`, where both are sums over one map and an invariant says `p.released <= p.total` for each entry | Store the difference too, with `invariant left + released == totals`. See [this contract](../tests/core/unseen/redundant/PartsWithRest.hence) |
| `shares == 0 \|\| assets > 0`, if a method pays out `n * assets / shares` for `n <= shares` | Treat the last holder on its own: `if n == shares` sets both fields to zero, and `else` has the formula |
| `held = ?` together with `invariant each b: Buyer, b.deposit <= held`, even though `sum(Buyer.deposit) = held` fixes the value. The build says `a rule relates the unknown value to every place` | Write the change, `held += paid` and `held -= amount`. Or keep `held = ?`, leave the rule out and prove it with `hence prove` as `property P of Escrow { each b: Buyer, b.deposit <= held }` |

## A number can outgrow its storage

```hence
contract Counter {
  state total: UInt
  external add(n: UInt) { total += n }
}
```

```text
Rejected  unrepresentable
    line 3: total can need more than one word, for example after add(2), then add(2^256-1)
```

A `UInt` has no greatest value, but a storage word has one. The specification has to say what happens at the limit. If the protocol has one, declare it and require it where the number grows:

```hence
contract Counter {
  state total: UInt
  invariant total <= 10^30
  external add(n: UInt) {
    require total + n <= 10^30
    total += n
  }
}
```

If the limit is the word itself, write `state total: uint256`. A change above the limit then reverts, and the report lists this reason.

## Cannot schedule the stack

```hence
contract Desk {
  state taken: uint256
  error Taken(UInt)
  external take(n: UInt) {
    require taken == 0 else Taken(taken)
    taken = n
  }
}
```

```text
Rejected  unrepresentable
    take: cannot schedule the stack
```

This contract is right. The compiler of this release has a mistake: it refuses a check for zero if the error reports the same value and the method does not use the value again. It does not matter whether the value is stored or calculated. `owner == zero`, `!closed`, `taken < 1` and `a == 0 && b == 0` are refused in the same way. An argument of the method can be checked and reported like this.

Write the check with a one on both sides. The rule and the error stay the same, and this verifies:

```hence
contract Desk {
  state taken: uint256
  error Taken(UInt)
  external take(n: UInt) {
    require taken + 1 == 1 else Taken(taken)
    taken = n
  }
}
```

For an address or a flag, leave the value out of the error. It also verifies if the method uses the value once more after the check, for example with `taken += n` or in an event.

## The specification allows several answers

A field written with `= ?` has to be determined by the invariants. If several values are possible, the build fails with `Rejected  condition` and shows two of them:

```text
    The invariants allow more than one value for reserve, such as 0 and 1
    `= ?` stands for the only value. Write `= min ?` or `= max ?`, or add an equation that determines it
```

Add the missing equation as an `invariant`, or use `min ?` or `max ?` if you want the least or the greatest value. See [unknown values](core-language.md#unknown-values).

## A call reverts without data

Only `require` with `else` gives a reason. A failed call to another contract, a subtraction below zero and a number that does not fit give none, and what the other contract said is lost. See [the data of a revert](core-language.md#the-data-of-a-revert). `hence explain` lists every reason with its line.

## The report lists a reason that you did not expect

The list has every reason that can occur, and also those that the engine could not prove impossible. So first ask whether a call can get there. If one can and should not revert, change the statement in that line. If you are sure that none can, the source often lacks the fact that you have in mind. Write it as an `invariant`: every method has to keep it, and the engine then uses it to leave the reason out. If the reason stays, the package is still correct. The list is only longer than necessary.

## The reader refuses a statement

| Message | What to do |
| --- | --- |
| `unknown function or transition worth, a transition is declared before it is used` | Move the transition above its first use. If it is there already, it stands inside a formula or a `require`: write `let n = worth(units)` first |
| `name the chosen number with let first` | Write `let n = max ? { ... }`, then `return n` |
| `name the unknown with let first` | Choose the number with `let`, then assign it to the field of the record |
| `price is already defined` | A field, a constant, a member of an `enum` or another value has this name. [Names](core-language.md#names) has the rule and the reserved words |

## A property is not proved

The report names the method that can break it, with the line and the values. If it shows no values, the property may still be false, or too hard for the search. Check first whether one call can break the claim. Often an invariant is missing that makes it true, and `hence prove` can prove that one as well.

## Commands and files

| Message | What to do |
| --- | --- |
| `Install Elan (https://lean-lang.org/install/) and add lake to PATH.` | The command needs Lean, which Elan installs |
| `compiling the engine. This happens once and takes several minutes` | Wait. Each version of Hence does this at its first use |
| `the engine needs Z3 and cvc5` | Only in a checkout, since the installed command brings both. The message names the command that installs them |
| `PACKAGE exists` | `build` never overwrites. Choose a new path |
| `no such file` | The path is relative to the folder in which you run the command |

## Report a problem

Include the output of `hence --version`, the full command, the source file and the first error. A small source that fails is more useful than a large one.
