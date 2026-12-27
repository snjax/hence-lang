# Troubleshooting

**You have a message:** look it up in [Messages](messages.md). Every message stands there with its cause and a repair. If there are several, start with the first, since later ones often follow from it.

This page helps where one line is not enough: how to read an open condition, what the build does while you wait, and what to do if a correct contract is refused.

## A condition of the proof is open

An open condition does not show that the contract is wrong. If the search found numbers that break the condition, the report shows them. Take the [vault](../examples/core/Vault.hence) and let `deposit` round in the wrong direction, with `min ?` and `>=`:

```text
Rejected  condition
  deposit(uint256), line 25, success 2.7
    The call can break the invariant in line 15: nondecreasing((assets + 1) / (supply + virtual))
    For example with
      amount = 1, caller = 0
      supply 1 → 500002, assets 1 → 2, Holder.shares[caller] 0 → 500001
    The search tried some facts on samples only, so check these numbers before you rely on them
What was open in the proof is left out where an example shows the fault. --show-proof prints it in the words of Lean, and --json has all of it
```

`success 2.7` is the way through the bytecode at which the proof stopped. You do not need it. **The method, the invariant and the numbers say where to look.** The line is only where the path ended, often the last `emit` or payment, and the mistake is usually above it: here it is in line 18, and the report names line 25. Before the call the price of a share is 2/1000001, and after it 3/1500002, which is a little less. A field that keeps its value is only shown if the invariant reads it. Each number of an argument that is a list has the name `to[?]`, because the report does not know its place in the list.

The way through the bytecode can also be called `start of the loop` or `round of the loop`, although a source has no loops: the bytecode searches for the value of `max ?` or `min ?` in one, and it goes through the members of a list in one. If the report has several conditions, begin with those that show numbers. The others are often a consequence of the same mistake.

With `--show-proof` the report goes on with the condition as the proof has it, and with the facts that the proof knows. Without an example these lines are always there:

```text
    This is open in the proof:
    (s "assets" [] + 1) *
          ((word_5 + s "supply" []) % 2^256 +
            1000000) ≤
        ((amount + s "assets" []) % 2^256 + 1) *
          (s "supply" [] + 1000000)
```

`s "assets" []` is the field `assets` before the call, and `s "Holder.shares" [sender]` the entry of the caller. A `word_5` is a word that the bytecode has read or computed, and the facts below the condition say which one.

If the report shows no numbers, it says `It is not proved that the call keeps the invariant`. Then the invariant can be false or too hard for the proof. To find out, copy the source, take this invariant out of the copy, and state it as a [property](checking/properties.md) of the copy:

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

## Other questions

| You see | Read |
| --- | --- |
| A number `can need more than one word` | [`uint256` or `UInt`](reference/state.md#fields) |
| `The invariants allow more than one value` | [A field that the invariants determine](reference/unknowns.md#a-field-that-the-invariants-determine) |
| A call reverts without data | [The data of a revert](reference/reverts.md#the-data-of-a-revert) |
| The report lists a reason that you did not expect | [When a call reverts](reference/reverts.md) |
| A property is not proved | [If the proof fails](checking/properties.md#if-the-proof-fails) |

## Report a problem

Open an issue at [github.com/snjax/hence-lang](https://github.com/snjax/hence-lang/issues). Include the output of `hence --version`, the full command, the source file and the first error. A small source that fails is more useful than a large one.
