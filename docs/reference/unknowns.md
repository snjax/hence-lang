# Unknown values

A specification can say which value it wants, and leave it to the compiler how to find it. `?` stands for the unknown value.

```hence verified
contract Shop {
  state stock, sold: UInt
  invariant stock + sold == 1000

  constructor() { stock = ? }

  external sell(count: UInt) {
    sold += count
    stock = ?
  }

  external view units(budget: UInt, price: UInt) {
    let n = max ? { n * price <= budget }
    return n
  }
}
```

`units` returns the greatest number that the budget pays for, and `stock = ?` is the only value for which the invariant holds. There are two kinds of unknowns: a number that a condition determines, and a field that the invariants determine.

```ebnf
Unknown     = [ "min" | "max" ] "?" .
```

## The greatest or the least number

`let n = max ? { c }` names the greatest number for which `c` is true, and `let n = min ? { c }` the least. The condition can use the name `n` and everything that is known at this line.

```hence verified
contract Boxes {
  external view fill(items: UInt, size: UInt) {
    let full = max ? { full * size <= items }
    let boxes = min ? { boxes * size >= items }
    return (full, boxes)
  }
}
```

For `fill(10, 4)` the answer is 2 and 3. **`max ?` with `<=` rounds down, and `min ?` with `>=` rounds up.** So the direction of the rounding is visible in the source, and the certificate covers it.

If there is no such number, the call reverts without data. Here this is the case for `size == 0`: every number of full boxes would fit, so there is no greatest one.

An unknown is not part of an expression. `1 + max ? { … }` and `if c then a else max ? { … }` are errors:

```hence refused
contract Mixed {
  external view f(n: UInt) {
    let m = 1 + max ? { m * m <= n }
    return m
  }
}
```

```text
line 3: a search with ? cannot stand inside of an expression. It is a statement of its own in the body of a method or transition, such as let x = max ? { … }, and the expression then uses x
```

Name the number first, and use the name in the next line. If the call shall not revert where the number is not needed, put the `let` into a branch. To use the same search in several methods, let a [transition](methods.md#transitions) return the number.

Meaning: [`Step.choose`](../../Hence/Core/Spec/Syntax.lean), and [`Choice.Picks`](../../Hence/Core/Spec/Meaning.lean) says which number it is.

## A field that the invariants determine

`x = ?` gives a field the only value for which all [invariants](invariants.md) hold after the call. The other fields have their new values already: in `sell` above, `sold` has grown by `count`.

| Statement | The new value of `x` |
| --- | --- |
| `x = ?` | The only one that the invariants allow |
| `x = min ?` | The least one that they allow |
| `x = max ?` | The greatest one that they allow |

If they allow no value, the call reverts without data. So `sell(1001)` reverts, although the method has no `require`: with 1,001 sold units no `stock` would satisfy the invariant.

If several values are possible and the source does not say which one, the build refuses the contract:

```hence unproved
contract Loose {
  state used, free: UInt
  invariant used + free <= 100

  external take(n: UInt) {
    used = n
    free = ?
  }
}
```

```text
Rejected  condition
  take(uint256), line 7, success 2.2
    The invariants allow more than one value for free, such as 0 and 1
    `= ?` stands for the only value. Write `= min ?` or `= max ?`, or add an equation that determines it
```

With `free = max ?` there is one answer.

* The left side is a field, or a field of a record such as `Member(caller).units`. `?` with nothing else only makes sense if an invariant mentions this field.
* `?` takes care of its own field only. If a call can break another invariant, this does not become a reason to revert. The build refuses the contract and shows such a call.
* The statement stands outside of every `if`, once for each field and call. Let the branches change the other fields, and write `x = ?` below them. A transition that contains it can be used once in a method, and not in a branch.
* Credits can stand beside it, as in `x += n` and `x = ?`. They are not added to the old value then. They only say that the new value is `n` at least, and the call reverts if the invariants leave less.

Meaning: [`Change.solve`](../../Hence/Core/Spec/Syntax.lean) is the statement, [`Solution`](../../Hence/Core/Spec/Meaning.lean) says which new states are possible, and [`Best`](../../Hence/Core/Spec/Meaning.lean) which one of them is meant.

## A field with a condition of its own

`x = max ? { c }` is short for a `let` and an assignment. The condition alone determines the number, and in it `x` is the new value:

```hence verified
contract Loan {
  state collateral, limit: uint256

  external pledge(amount: uint256, rate: uint256) {
    collateral = amount
    limit = max ? { limit * 100 <= amount * rate }
  }
}
```

The invariants take no part in the choice. If the number can break one, the build refuses the contract.

For a field of a record use a `let`: `let n = max ? { … }` and then `me.units = n`.

Meaning: the same as for the greatest or the least number, with [`Step.choose`](../../Hence/Core/Spec/Syntax.lean) and then [`Step.write`](../../Hence/Core/Spec/Syntax.lean).

## Curves

```ebnf
Curve       = "curve" name Variables "=" name "{" { "let" name "=" Expression } Expression "}" .
```

A `curve` names a number by a condition, for a formula that no operator computes:

```hence verified
contract Roots {
  curve root(a: UInt) = r { r^2 >= a }

  external view side(area: UInt) {
    let s = min ? { root(area) <= s }
    return s
  }

  external view longerThan(area: UInt, n: UInt) = root(area) > n
}
```

The braces hold one comparison with `>=` or `<=`. It is false for every number below `r` and true from `r` on. So `root(a)` is the exact root, which is in general no whole number. It is therefore not a value, and can only be compared with a number:

| You write | It means | In words |
| --- | --- | --- |
| `root(a) <= s` | `s^2 >= a` | The condition holds at `s` |
| `root(a) > s` | `s^2 < a` | It does not hold at `s` |
| `root(a) < s` | `s^2 > a` | It holds at `s`, and the two sides differ |
| `root(a) >= s` | `s^2 <= a` | The opposite of the line above |
| `root(a) == s` | `s^2 == a` | The two sides are equal at `s` |

`side(10)` is 4, because 3^2 is less than 10 and 4^2 is not.

A condition with `<=` works in the same way. For `curve parts(a: UInt) = r { a / (r + 1) <= 3 }`, `parts(a) <= s` means `a / (s + 1) <= 3`.

**Choose the sign that holds for large numbers.** The reader does not check that the condition stays true once it is true. `a / (r + 1) >= 3` holds for small numbers and fails for large ones, so with this sign every comparison would mean the opposite of what one reads.

`let` lines can stand above the condition, and a curve can use the fields of the contract.

Meaning: none of its own, the reader writes the comparison out. See [`Globals.sides`](../../Hence/Core/Spec/Resolve.lean).

## What the compiler can find

The search has to be compiled and proved, so not every condition works. These forms do:

* A product with the unknown on one side, such as `n * price <= budget`. This becomes one division.
* A condition that grows with the unknown, such as `n^2 * a + n * b <= c`. This becomes a search with a proved bound for its steps.
* State the condition **without a rounded division** where you can: `n * price <= budget` and not `n <= budget / price`.
* Compute with a `let` above what does not depend on the unknown.

[A correct contract is refused](../troubleshooting.md#a-correct-contract-is-refused) shows more ways to write a condition that the proof does not find.

Meaning: none, these are limits of the compiler and the proof.
