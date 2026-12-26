# Troubleshooting

Start with the first error, since later ones often follow from it. The exit code is 3 if a source or a package was rejected, 2 for a mistake in the command, 130 if you stopped it and 1 for any other error.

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
| `Rejected  unrepresentable` | A number can outgrow the storage or the word that holds it. The report shows calls that lead there |
| `Rejected  unsupported` | The engine cannot compile this yet. The message says what, and the [language page](core-language.md) has the reasons |
| `Rejected  callee` | The package of another contract is missing or was refused. Pass `--callee SOURCE PACKAGE`. If it was built from another contract of the same name, build it again from the one in your source |
| `Rejected  bytes` or `hints` | The files in the package do not belong together. Do not deploy it |
| `Rejected  layout` | It was not proved that the storage layout keeps all values apart |
| `Rejected  example` | No creation of the contract is known to succeed. Name one with `--example` |
| `the certificate failed for no stated reason` | Lean ended without a result and without a reason that Hence knows. Nothing is decided about the contract. This is a fault of Hence |
| `Lean reached its limit of N GB of memory` or `Lean was killed from outside, most likely because the memory ran out` | What Lean had not finished is undecided. Give it more with `--memory GB`, or try again on a machine with more memory |

`a search with ? cannot stand inside of an expression` means that `min ?` or `max ?` is a part of something larger, as in `1 + max ? { ... }`. It needs [a name of its own](core-language.md#unknown-values), and the expression then uses the name.

## A condition of the proof is open

An open condition does not show that the contract is wrong. If the search found numbers that break the condition, the report shows them. Take the [vault](core-language.md#a-vault) and let `deposit` round in the wrong direction, with `min ?` and `>=`:

```text
Rejected  condition
  deposit(uint256), line 25, success 2.7
    The call can break the invariant in line 15: nondecreasing((assets + 1) / (supply + virtual))
    For example with
      amount = 1, caller = 0
      supply 0 → 333334, assets 2 → 3, Holder.shares[caller] 0 → 333334
    The search tried some facts on samples only, so check these numbers before you rely on them
    This is open in the proof:
    (s "assets" [] + 1) *
          ((word_5 + word_2) % 1157…9936 + 1000000) ≤
        ((amount + word_7) % 1157…9936 + 1) *
          (s "supply" [] + 1000000)
```

Before the call the price of a share is 3/1000000, and after it 4/1333334, which is a little less. A field that keeps its value is only shown if the invariant reads it. Each number of an argument that is a list has the name `to[?]`, because the report does not know its place in the list.

The last lines are the condition as the proof has it. `s "assets" []` is the field `assets` before the call, and `s "Holder.shares" [sender]` the entry of the caller. A `word_5` is a word that the bytecode has read or computed, and the facts below the condition say which one. The long number, here shortened, is 2^256.

If the report shows no numbers, it says `It is not proved that the call keeps the invariant`. Then the invariant can be false or too hard for the proof. To find out, copy the source, take this invariant out of the copy, and state it as a [property](core-language.md#properties) of the copy:

<!-- hence file=Copy.hence
contract Vault {
  const virtual = 10^6
  state assets, supply: UInt
  invariant assets <= 2^112 && supply <= 2^132
  external deposit(amount: UInt) {
    let minted = max ? { minted * (assets + 1) <= amount * (supply + virtual) }
    require assets + amount <= 2^112 && supply + minted <= 2^132
    assets += amount
    supply += minted
  }
}
-->
```hence verified
import "Copy.hence"

property Price of Vault {
  nondecreasing((assets + 1) / (supply + virtual))
}
```

If `hence prove` proves the property, the source is right in this point, and only the proof about the bytecode is missing.

Some invariants hold already because of the others and the methods, and the proof does not always see it. If no other proof needs such an invariant, you can leave it out.

## What the build says while it runs

Once a minute the build writes a line such as this one:

```text
Vault: 4 min: 110 parts ended, 2 open, busy for 75 s with deposit(uint256), success at pc 475, and with 3 more
```

* **`open` counts the parts that have ended without a proof.** If there is one, expect a refusal. The build shows the conditions themselves only at the end, in the report.
* **`Lean puts the proofs together` says only that no part is running at the moment.** Others can still begin.
* **If it names other paths all the time, more threads help.** On a machine with 16 or more threads and enough free memory the build proves up to 14 paths at a time. **If it stays with the same path for many minutes, only more time helps:** a single path does not get faster with more threads. We have seen paths of 18 minutes that were proved in the end.
* **If the memory is full, the build ends and shows the conditions that were already open.** If you stop it yourself with Ctrl-C, it names the methods for which it had found no proof and those that it was still busy with.

## A correct contract is refused

This version has no proof for some correct forms. The build then refuses them or gives no answer. Two rules help with many of them:

* **A sum needs no limit of your own:** store it as `uint256`. **A quotient often needs one,** on the numbers that are multiplied and on the divisor: as an invariant that is checked where the number grows, or as a `require` above the quotient. Choose a number that no real amount reaches, such as 2^112 for a token, because every call beyond it reverts, also a repayment. Build without a limit first, since one that the proof does not need can also cost it.
* **Write the `require` with the limit above the `let` with the quotient.** If the number is a field, state the limit as an invariant as well.

Not every contract with a form on the left is refused. Build yours first, and look here if it is. Each form on the right was proved in a small contract. A larger contract can still need another limit.

| Refused for now | What verifies |
| --- | --- |
| A vault that divides by `supply + 1`, without a limit on `supply`. Our small examples verify without one, a larger vault with ranks and a divided exit fee does not | `invariant supply < 2^256 - 1`, and `require supply + minted < 2^256 - 1` in each method that adds shares |
| A divisor with a number that the method has just computed: `(mine + units) * (loans + n) / (shares + units)` after `let units = min ? { ... }`, if nothing limits `loans` and `shares` | A limit on both, such as `invariant loans <= 2^112 && shares <= 2^112`, with `require loans + n <= 2^112` and `require shares + units <= 2^112` in the method |
| A product of two unknown numbers as the divisor: `min ? { a * b * c <= n * (d * e) }` | `require d * e < 2^256` above it |
| A divisor that can need more than two words, such as the square of a sum, `min ? { left * (stock + amount)^2 >= stock^2 * other }`, if the limit on `stock + amount` stands below a `require` that uses `left`. The build says "division by a value of 3 words" | The limit above the quotient, `require stock + amount <= 2^84`. The same helps for a debt with its interest: `require owed <= 2^112` before the division by `owed`. A call that breaks both conditions then gets the error of the limit |
| The least pledge for a loan at a price from another contract: `min ? { least * price * limit >= owed * 10^20 }`, also with `invariant limit <= 90` | `require owed <= 2^128` above it, with the same invariant |
| A share price that subtracts a reserve and has an interest index with a cap: `cash + loans * next - reserve` as the divisor, after `let next = if grown <= top then grown else top` | Pay the reserve in new shares of the pool, so that the divisor is a sum. With the invariant that no call lowers the price of a share, this form is refused too |
| A divisor that adds a value with a floor or a cap to a product and then subtracts: `offer * weight / (pool * 10^18 + base - owed)`, after `let base = if price < floor then floor else price` | `require pool * 10^18 + base < 2^256` between the two lines, so that the sum fits one word. This helps if the subtracted number has no factor, as here. It does not help if it has one, as in `a * RAY + u - r * RAY`, which is common in lending |
| Two parts of one amount that have to be at most `price` together, such as `price * house / 10000 + price * a.part / 10000`, if `a.part` is bounded only by another field: `a.part <= most` and `house + most <= 10000` | State the sum for the rate itself as well: `invariant each a: Artist, house + a.part <= 10000`. It follows from the other two, so the contract stays the same. Or `require house + a.part <= 10000` in the method |
| A new record under a counter, `let f = Flow(count)`, if an invariant such as `f.withdrawn <= f.deposit` uses a field that the method does not set. The message shows a record that exists before `count` has reached it | Set the field: `f.withdrawn = 0` |
| `min ? { with(i, y, left) * with(i, y, right) >= kept }`, where `with(i, y, k)` is `if k == i then y else stock[k]`. The report says `it is not proved that the code finds the number` | `let other = if i == left then stock[right] else stock[left]` above it, and then `min ? { y * other >= kept }` |
| `supply = ?` in a branch, or in a transition that a method uses twice | Let branches and transitions change only the shares, and write `supply = ?` once, below them |
| An invariant that compares a stored time with another field, such as `until <= from + 100`, if a method writes `from = now` | `require from <= now` in this method |
| A method with much calculation, such as a loan with an index that grows with the time, a price and several quotients. The build says that the search ran out of its budget, or gives no answer | If the contract uses the block time, build with `--clock 64`. The theorem then holds for block times below 2^64 seconds. If the build gives no answer, more time can help. For some of these methods we know no way yet |

## A number can outgrow its storage

```hence refused
contract Counter {
  state total: UInt
  external add(n: UInt) { total += n }
}
```

```text
Rejected  unrepresentable
    line 3: total can need more than one word, for example after add(2), then add(2^256-1)
```

The same cause can come as `Rejected  condition`, with `the new value of total has to fit one word of the storage`. The way out is the same.

A `UInt` has no greatest value, but a storage word has one. The specification has to say what happens at the limit. If the protocol has one, declare it and require it where the number grows:

```hence verified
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
| `expected an expression`, at `require paid > 0, "text"` | Write `require paid > 0 else "text"` |
| `unknown declaration mapping` | A table is an entity with a key: `entity Giver(who: address) { given: uint256 }` |
| `expected (`, at `send n to owner` | Write `send(owner, n)` |
| `price is already defined` | A field, a constant, a member of an `enum` or another value has this name. [Names](core-language.md#names) has the rule and the reserved words |

## A property is not proved

The report names the method, with the line and the values. If it says `fails`, it also lists calls that break the property, so the property is false. If it says `is not proved`, the property can be true or false. Values below that line are only a hint: one call would break the property from that state, but the state may be impossible. Check first whether your contract can get there. Often an invariant is missing that makes it true, and `hence prove` can prove that one as well.

## Commands and files

| Message | What to do |
| --- | --- |
| `Install Elan (https://lean-lang.org/install/) and add lake to PATH.` | The command needs Lean, which Elan installs |
| `compiling the engine. This happens once and takes several minutes` | Wait. Each version of Hence does this at its first use. It took about 3 minutes here with 16 threads, and 6 with four |
| `the engine needs Z3 and cvc5` | Only in a checkout, since the installed command brings both. The message names the command that installs them |
| `PACKAGE exists` | `build` never overwrites. Choose a new path |
| `no such file` | The path is relative to the folder in which you run the command |

## Report a problem

Open an issue at [github.com/snjax/hence-lang](https://github.com/snjax/hence-lang/issues). Include the output of `hence --version`, the full command, the source file and the first error. A small source that fails is more useful than a large one.
