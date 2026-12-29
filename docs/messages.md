# Messages

Every message with its cause and a repair. Search this page for a few words of your message, without the names, since those come from your source. If there are several messages, start with the first.

```text
Rejected  source
    line 2: expected :
```

The first line has the reason, and the second one the place and the message.

| Reason | Meaning |
| --- | --- |
| `source` | The source has an error, or the package was built from a different source. Even a space counts |
| `unsupported` | The engine cannot compile this yet |
| `unrepresentable` | A number can outgrow the word that holds it, or the compiler has no code that finds a chosen number |
| `callee` | The package of another contract is missing or was refused. Pass `--callee SOURCE PACKAGE` |
| `condition` | A condition of the proof is open. See [the report](#the-report-of-a-proof) |
| `gas` | No bound was proved, or a method needs more gas than a transaction can have |
| `bytes`, `hints` | The files of the package do not belong together. Do not deploy it. Build it again |
| `layout` | It was not proved that the storage keeps all values apart |
| `example` | No creation of the contract is known to succeed. Name one with `--example` |

In the small sources below, a line with `-` causes the message and a line with `+` repairs it. A line such as `@@ B.hence @@` begins another file.

## Text

### `the closing quote of a text is missing`

Every `"` needs a second one in the same line.

```diff
  contract A {
    external f(n: UInt) {
-     require n > 0 else "too small
+     require n > 0 else "too small"
    }
  }
```

### `nothing stands at the end of a line, so leave out the ;`

```diff
  contract A {
    state x: UInt
-   external f() { x = 1; }
+   external f() { x = 1 }
  }
```

### `the type of a result stands behind a colon, as in f(n: UInt): UInt`

```diff
  contract A {
-   external double(n: UInt) returns (UInt) { return 2 * n }
+   external double(n: UInt): UInt { return 2 * n }
  }
```

### `the reason stands behind else, as in require n > 0 else "too small"`

```diff
  contract A {
    state x: UInt
    external f(n: UInt) {
-     require n > 0, "too small"
+     require n > 0 else "too small"
      x = n
    }
  }
```

### `a comment begins with // and ends with its line`

There are no comments between `/*` and `*/`.

```diff
- /* The books of the shop. */
+ // The books of the shop.
  contract A { state x: UInt }
```

### `a comment contains the character 8238, which can hide where it ends`

Some characters change the direction or the place in which an editor shows a text. A reader could then take code for a comment. The number is the character in Unicode. Remove it.

<!-- case:
  contract A {
-   // ‮ backwards
+   // backwards
    state x: UInt
  }
-->

### `expected printable ASCII`

A text in quotes holds only the letters, digits and signs of ASCII, from the space to `~`. Comments can hold any language.

```diff
  contract A {
    external f(n: UInt) {
-     require n > 0 else "größer als null"
+     require n > 0 else "greater than zero"
    }
  }
```

### `the file begins with a byte order mark. Save it as UTF-8 without one`

Some editors put three invisible bytes in front of a file. Save it as "UTF-8", without "BOM".

<!-- case:
- ﻿contract A { state x: UInt }
+ contract A { state x: UInt }
-->

### `bad number 1_000`

A number has only decimal digits, or `0x` and hexadecimal ones. For a long one write a power or a product, such as `10^18`.

```diff
  contract A {
-   const cap = 1_000
+   const cap = 1000
    state x: UInt
    invariant x <= cap
  }
```

## Structure of a file

### `expected contract`

Outside of a contract only `import`, `interface`, `assumption`, `contract` and, in a file of its own, `property` can stand. There is no line for the version of the compiler.

```diff
- pragma hence
  contract A { state x: UInt }
```

### `expected a contract`

The file has no contract at all.

```diff
- // nothing here yet
+ contract A { state x: UInt }
```

### `imports come first`

Every `import` stands above the first interface and the first contract.

```diff
@@ B.hence @@
  contract B { state y: UInt }
@@ A.hence @@
- contract A { state x: UInt }
  import "B.hence"
+ contract A { state x: UInt }
```

### `no file C.hence`

The path of an `import` is relative to the folder of the file that has it.

```diff
@@ B.hence @@
  contract B { state y: UInt }
@@ A.hence @@
- import "C.hence"
+ import "B.hence"
  contract A { state x: UInt }
```

### `A.hence and this file import each other`

Two files cannot import each other. Move what both need into a third file.

```diff
@@ B.hence @@
- import "A.hence"
  contract B { state y: UInt }
@@ A.hence @@
  import "B.hence"
  contract A { state x: UInt }
```

### `a function is one formula behind =. A transition holds statements`

A `function` names a formula and changes nothing. Lines that change the state are a `transition`, which is called like a method.

```diff
  contract A {
    state x: UInt
-   function add(n: UInt) { x += n }
+   transition add(n: UInt) { x += n }
    external f() { add(1) }
  }
```

### `unknown declaration mapping`

The word does not begin a declaration of a contract. Here a `mapping` of Solidity becomes an entity. [Contracts and state](reference/state.md) lists the declarations.

```diff
  contract A {
-   mapping(address => uint256) balances;
+   entity Account(owner: address) { balance: UInt }
  }
```

### `calls are closed to reentry by default, remove the guard declaration`

While a contract calls another one, all its methods are closed anyway. Methods that shall stay open are named at the call, with `during`.

```diff
  contract A {
-   guard reentry
    state x: UInt
  }
```

### `a property needs a file of its own that imports A. Use hence prove for that file, and hence build and hence explain for the file of the contract`

`hence build` and `hence explain` read contracts, and `hence prove` reads properties.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) { require n > x x = n }
  }
- property Grows of A { nondecreasing(x) }
```

### `contract A is declared twice`

Two contracts have the same name, also if one of them comes from an imported file.

```diff
  contract A { state x: UInt }
- contract A { state y: UInt }
+ contract B { state y: UInt }
```

### `unknown contract B`

`extends` and `create` need the other contract above this one, in the same file or in an imported one.

```diff
- contract A extends B { state x: UInt }
+ contract B { state y: UInt }
+ contract A extends B { state x: UInt }
```

### `circular extends`

Two contracts extend each other.

```diff
- contract A extends B { state x: UInt }
+ contract A { state x: UInt }
  contract B extends A { state y: UInt }
```

### `a contract takes over everything that it extends. Leave the method out of the other contract`

To share only a part, put that part into a contract of its own. Several contracts can extend it.

```diff
+ contract Base { state y: UInt }
- contract B {
+ contract B extends Base {
-   state y: UInt
    external f() { y = 1 }
  }
- contract A extends B except (f) { state x: UInt }
+ contract A extends Base { state x: UInt }
```

### `end of file: expected a declaration`

A brace is not closed. The line is the last one of the file, and the open brace can be far above it.

```diff
  contract A {
    state x: UInt
    external f() {
      x = 1
-
+   }
  }
```

### `expected {`

The body of a method, a condition or a declaration begins with `{`. A method that is only a formula can have `=` and the formula instead.

```diff
  contract A {
    state x: UInt
-   external f()
+   external f() {
      x = 1
    }
  }
```

### `expected :`

Each field and each parameter has a type behind a colon.

```diff
  contract A {
-   state x
+   state x: UInt
  }
```

### `too many names`

One declaration takes at most 64 names. Write a second one.

<!-- case:
  contract A {
-   state «65|x%|, »: UInt
+   state «64|x%|, »: UInt
  }
-->

### `too many declarations`

A contract has at most 1,023 declarations.

<!-- case:
  contract A {
-   «1024|state x%: UInt|\n»
+   «1023|state x%: UInt|\n»
  }
-->

### `end of file: too many contracts`

A file and its imports have at most 63 contracts together.

<!-- case:
- «64|contract A% { state x: UInt }|\n»
+ «63|contract A% { state x: UInt }|\n»
-->

### `list is too long`

A list has at most 256 members.

<!-- case:
  contract A {
    state x: UInt
-   external f() { x = [«257|%|, »][0] }
+   external f() { x = [«256|%|, »][0] }
  }
-->

## Names

### `expected a name`

A name is missing, or there is something else in its place.

```diff
  contract A {
-   state: UInt
+   state x: UInt
  }
```

### `expected a name, found event`

The word belongs to the language. [All words](reference/index.md) has the list. If other contracts need it as the name of a method, say so in the [`abi` section](reference/abi.md#another-name-outside), as in `phase as state()`.

```diff
  contract A {
-   state event: UInt
+   state happened: UInt
  }
```

### `expected a name`

A type is one word, if needed with a list in brackets behind it. No parentheses stand around it.

```diff
  contract A {
-   state x: (UInt)
+   state x: UInt
  }
```

### `name price is declared twice`

Two declarations of a contract have the same name. This includes the fields that a contract gets with `extends`.

```diff
  contract A {
    state price: UInt
-   const price = 5
+   const least = 5
  }
```

### `price is already defined`

A parameter or a `let` has the name of a field, a constant, a member of an `enum` or another value of this method. The name would then mean two things.

```diff
  contract A {
    state price: UInt
-   external change(price: UInt) { }
+   external change(next: UInt) { price = next }
  }
```

### `sum has its own meaning in an invariant, choose another name`

`sum` and `nondecreasing` have a meaning in every invariant.

```diff
  contract A {
-   state sum: UInt
+   state total: UInt
  }
```

### `value cannot name a transition, it belongs to calls and payments`

`value`, `from`, `to` and `of` have a meaning in calls and payments. A field or a parameter can have these names, a transition cannot.

```diff
  contract A {
    state x: UInt
-   transition value(n: UInt) { x = n }
+   transition worth(n: UInt) { x = n }
    external f(n: UInt) {
-     value(n)
+     worth(n)
    }
  }
```

### `unknown name total`

Nothing with this name is declared here. Look for a slip of the pen, for a parameter of another method, and for a `let` below this line.

```diff
  contract A {
    state sold: uint256
    external f(n: UInt) {
-     sold = total + n
+     sold = sold + n
    }
  }
```

### `unknown name total`

Nothing has this name. The same message comes for a value on the right side.

```diff
  contract A {
    state sold: uint256
    external f(n: UInt) {
-     total += n
+     sold += n
    }
  }
```

### `only state can be assigned`

The left side of an assignment is not a field of the contract, but a constant, for example.

```diff
  contract A {
-   const cap = 100
+   state cap: uint256
    external f(n: UInt) { cap = n }
  }
```

### `more names a value that never changes. Write let more = if … then … else …, or give the new value another name`

A `let` gives a name to a value and never changes. Write the choice into it, or take a second name.

```diff
  contract A {
    state sold: uint256
    external f(n: UInt) {
-     let more = n
-     if n > 5 { more = 5 }
+     let more = if n > 5 then 5 else n
      sold += more
    }
  }
```

### `fee was declared inside of a branch or a loop and ended with it. Declare it before, such as let fee = if c then a else b`

A `let` ends with the branch or the `each` in which it stands.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) {
-     if n > 100 { let fee = 2 } else { let fee = 1 }
+     let fee = if n > 100 then 2 else 1
      x = fee
    }
  }
```

### `unknown field number`

The block has only its time, and the word for it is `now`. The number of the block, its base fee and the like do not exist here.

```diff
  contract A {
    state x: uint256
    external f() {
-     x = block.number
+     x = now
    }
  }
```

### `write caller in place of msg.sender`

The three words from Solidity are `caller`, `paid` for `msg.value` and `now` for `block.timestamp`.

```diff
  contract A {
    state owner: address
-   constructor() { owner = msg.sender }
+   constructor() { owner = caller }
  }
```

### `write paid in place of msg.value`

`paid` is the ether that came with the call.

```diff
  contract A {
    state held: uint256
-   external payable give() { held += msg.value }
+   external payable give() { held += paid }
  }
```

### `write now in place of block.timestamp`

`now` is the time of the block in seconds.

```diff
  contract A {
    state start: uint256
-   external open() { start = block.timestamp }
+   external open() { start = now }
  }
```

### `f accepts no ether, so paid is always 0 in it. Declare it as payable, or leave paid out`

A call with ether reverts if the method is not `payable`. The message also comes for a transition that this method uses.

```diff
  contract A {
    state held: uint256
-   external f() { held += paid }
+   external payable f() { held += paid }
  }
```

### `the constructor accepts no ether, so paid is always 0 in it. Declare it as payable, or leave paid out`

A constructor can accept ether too.

```diff
  contract A {
    state held: uint256
-   constructor() { held = paid }
+   constructor() payable { held = paid }
  }
```

### `address is a type, choose another name`

A type keeps its name, so that nobody reads a declaration in two ways.

```diff
  contract A {
-   state address: uint256
+   state home: uint256
  }
```

### `_ stands for a result that nobody needs, as in let _ = f(). It is not a name`

```diff
  contract A {
    state x: uint256
-   external f(_: UInt) { x = 1 }
+   external f(ignored: UInt) { x = 1 }
  }
```

### `expected a name, found paid`

`caller`, `paid` and `now` always speak about the current call, so nothing else can have these names.

```diff
  contract A {
    state held: uint256
    external take(n: UInt) {
-     let paid = n / 2
+     let half = n / 2
-     held -= paid
+     held -= half
    }
  }
```

## Types

### `unknown type uint`

[Types](reference/types.md) has all of them. `UInt` is a number without an upper limit, and `uint256` one that has to fit a word.

```diff
  contract A {
-   state x: uint
+   state x: uint256
  }
```

### `there is no type Nat. Write UInt, it has every natural number`

```diff
  contract A {
-   state x: Nat
+   state x: UInt
  }
```

### `data of any length cannot be passed on yet, so there is no type bytes`

A method takes a fixed number of words, or a text of limited length.

```diff
  contract A {
    state x: UInt
-   external f(data: bytes) { x = 1 }
+   external f(data: bytes32) { x = 1 }
  }
```

### `a text has a greatest length, such as String[64]`

The limit is a part of the type. `String[32]` holds at most 32 bytes, and in the ABI it is `string`.

```diff
  contract A {
-   state name: String
+   state name: String[32]
  }
```

### `no number has a sign, so there is no type int256. Declare UInt, and write int256 in the abi section if the value travels as this type`

If another contract answers with an `int256`, its method has the result `UInt` in the `interface`, and the [`abi` section](reference/abi.md) names the type of the answer. A negative answer then makes the call revert.

```diff
  interface Feed {
-   view latest(): int256
+   view latest(): UInt
  }
  contract A {
    endpoint Source using Feed
    state feed: Source
    state x: uint256
    external f() { x = call feed.latest() }
+   abi { Feed.latest(): int256 }
  }
```

### `a type has one pair of brackets, so there are no lists of lists and no lists of texts`

A [`relation`](reference/state.md#tables-with-several-keys) has a value for each pair of keys.

```diff
  contract A {
    enum Seat { first, second }
    enum Side { left, right }
-   state x: UInt[Seat][Side]
+   relation x(Seat, Side): UInt
  }
```

### `a list has a fixed length, such as address[3]`

The length of a list is a constant.

```diff
  contract A {
    state x: address
-   external f(to: address[]) { x = to[0] }
+   external f(to: address[3]) { x = to[0] }
  }
```

### `unknown enumeration Coin`

In the brackets behind a type stand a number or an `enum` of this contract.

```diff
  contract A {
-   state held: UInt[Coin]
+   enum Coin { DAI, USDC }
+   state held: UInt[Coin]
  }
```

### `` uint128 sets no limit here. Write UInt, and state the limit in a `require` or an invariant ``

Inside of a method numbers have no size, so the type would promise a limit that nothing checks. Small types stand only where a value comes in, goes out or is stored.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) {
-     let m: uint128 = n + 1
+     let m: UInt = n + 1
+     require m < 2^128
      x = m
    }
  }
```

### `a condition and a number cannot be compared`

A `bool` is not a number and is compared only with another one. It can stand in a `require` by itself.

```diff
  contract A {
    state on: bool
    state x: UInt
    external f() {
-     require on == 1
+     require on
      x = 1
    }
  }
```

### `expected a number`

Here a number has to stand, and this value is a condition, an address or a text.

```diff
  contract A {
    external payable f(on: bool) {
-     send(caller, on)
+     send(caller, if on then paid else 0)
    }
  }
```

### `expected gas`

After `with`, a payment names the gas that existing code passes on, and the word `gas` ends the form. Code of this compiler always
passes all gas, so there the payment has no `with`.

```diff
  contract A {
    external pay(to: address) {
-     send(to, 1) with 2300
+     send(to, 1)
    }
  }
```

### `a payment with a limit of gas describes code that exists already. The compiler always passes all gas`

`send(to, n) with 2300 gas` describes `transfer` and `send` of Solidity in a contract that someone else compiled. The compiler gives a
receiver all the gas that is left, so it builds only the payment without `with`.

```diff
  contract A {
    external pay(to: address) {
-     send(to, 1) with 2300 gas
+     send(to, 1)
    }
  }
```

### `expected a condition`

`require`, `if` and `where` take a comparison or a `bool`. A number does not count as true.

```diff
  contract A {
    state x: UInt
    external f() {
-     require x
+     require x > 0
    }
  }
```

### `expected a single value`

Lists have no comparison. Compare their members.

```diff
  contract A {
    state x: UInt[2]
    state y: UInt
    external f() {
-     require x == [1, 2]
+     require x[0] == 1 && x[1] == 2
      y = 1
    }
  }
```

### `` expected address, found a number. The empty address is `zero` ``

An address is not a number. The empty address has the name `zero`.

```diff
  contract A {
    state owner: address
    external f() {
-     owner = 0
+     owner = zero
    }
  }
```

### `` expected bytes32, found a number. The empty bytes32 is `bytes32("")` ``

A `bytes32` is not a number. The empty one is `bytes32("")`.

```diff
  contract A {
    state root: bytes32
    external f() {
-     root = 0
+     root = bytes32("")
    }
  }
```

### `` address and a number cannot be compared. The empty address is `zero` ``

A comparison of an address with 0 is written with `zero`.

```diff
  contract A {
    state x: UInt
    external f(to: address) {
-     require to != 0
+     require to != zero
      x = 1
    }
  }
```

### `only numbers are ordered`

`<`, `<=`, `>` and `>=` compare numbers. Addresses, texts and `bytes32` know only `==` and `!=`.

```diff
  contract A {
    state x: UInt
    external f(a: address, b: address) {
-     require a < b
+     require a != b
      x = 1
    }
  }
```

### `+ needs numbers`

Both sides of `+`, `-`, `*`, `/`, `%` and `^` are numbers.

```diff
  contract A {
    state on: bool
    state x: UInt
    external f() {
-     x = x + on
+     x = x + (if on then 1 else 0)
    }
  }
```

### `+= needs numbers`

`+=` and `-=` change numbers. Any other field gets a new value with `=`.

```diff
  contract A {
    state name: String[8]
    external f() {
-     name += "a"
+     name = "a"
    }
  }
```

### `the two branches have different types`

Both values of an `if` have the same type.

```diff
  contract A {
    state x: UInt
    external f(on: bool) {
-     x = if on then 1 else false
+     x = if on then 1 else 0
    }
  }
```

### `the index 5 is too large, the last one is 2`

The members of a list of three are 0, 1 and 2.

```diff
  contract A {
    state x: UInt[3]
-   external f() { x[5] = 1 }
+   external f() { x[2] = 1 }
  }
```

### `the index of a list has to be written out, such as x[0]. To choose with a value, use an enum in place of the length`

A list only has members that the source names. An `enum` has the same way in the ABI, and the caller can choose its member.

```diff
  contract A {
+   enum Seat { first, second, third }
-   external view f(owners: address[3], i: UInt) = owners[i]
+   external view f(owners: address[Seat], i: Seat) = owners[i]
  }
```

### `expected a member of Side, found a number. Declare the value with the type Side`

Only a written number such as `1` can stand for a member. In the ABI a member is a number anyway, and a number without a member makes the call revert.

```diff
  contract A {
    enum Side { left, right }
    state side: Side
-   external f(n: UInt) { side = n }
+   external f(n: Side) { side = n }
  }
```

### `Coin has no member ETH`

The `enum` does not have this member.

```diff
  contract A {
    enum Coin { DAI, USDC }
    state held: UInt[Coin]
-   external f() { held[Coin.ETH] = 1 }
+   external f() { held[Coin.USDC] = 1 }
  }
```

### `Coin is empty`

An `enum` has at least one member.

```diff
  contract A {
-   enum Coin { }
+   enum Coin { DAI }
    state held: UInt[Coin]
  }
```

### `only a list or a value with an enum in its type has an index`

Brackets stand behind a list or a field with a value for each member, not behind a single number.

```diff
  contract A {
    state x: UInt
    external f() {
-     x[0] = 1
+     x = 1
    }
  }
```

### `expected a list of 3 values, found a single value`

The field has a value for each member, so it gets a list of as many values. Or name one member, as in `x[0] = 0`.

```diff
  contract A {
    state x: UInt[3]
    external f() {
-     x = 0
+     x = [0, 0, 0]
    }
  }
```

### `+ cannot join one value for each member of Coin and one value for each member of Side`

Two lists are added member by member, so both belong to the same `enum` or have the same length.

```diff
  contract A {
    enum Coin { DAI, USDC }
    enum Side { left, right }
    state held: UInt[Coin]
    state limits: UInt[Side]
+   state most: UInt[Coin]
    external f() {
-     held = held + limits
+     held = held + most
    }
  }
```

### `empty list`

A list has at least one member.

```diff
  contract A {
    state x: UInt[2]
-   external f() { x = [] }
+   external f() { x = [0, 0] }
  }
```

### `list members have different types`

All members of a list have the same type.

```diff
  contract A {
    state x: UInt[2]
-   external f() { x = [1, true] }
+   external f() { x = [1, 1] }
  }
```

### `expected bytes32, found a number. A bytes32 is written as 0x with 64 hexadecimal digits`

A shorter one could mean the bytes at the left or at the right end, so write the zeros too.

```diff
  contract A {
    state id: bytes32
    external f() {
-     id = 0x01ffc9a7
+     id = 0x01ffc9a700000000000000000000000000000000000000000000000000000000
    }
  }
```

### `bytes32(…) takes a text in quotes. Other bytes are written as 0x with 64 hexadecimal digits`

A number does not become a `bytes32`. Declare the value as a `bytes32` where it comes from.

```diff
  contract A {
    state id: bytes32
-   external f(n: UInt) { id = bytes32(n) }
+   external f(n: bytes32) { id = n }
  }
```

### `bytes32 holds at most 32 characters`

`bytes32("…")` puts a text into one word. A longer text is a `String`.

```diff
  contract A {
    state name: bytes32
-   external f() { name = bytes32("a name that is longer than one word") }
+   external f() { name = bytes32("a shorter name") }
  }
```

### `LIMIT is not constant`

A `const` is known when the contract is compiled. What depends on a field is a `function`.

```diff
  contract A {
    state x: UInt
-   const LIMIT = x + 1
+   function LIMIT() = x + 1
-   external f() { x = LIMIT }
+   external f() { x = LIMIT() }
  }
```

## Expressions

### `expected an expression`

A value has to stand here. Often the word or sign belongs to another language: there is no negative number, no `++`, and `require` has `else` before its reason.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) {
-     x = -n
+     x = 100 - n
    }
  }
```

### `a condition compares two values with ==`

`=` changes a field or gives a name, `==` compares.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) {
-     require n = 5
+     require n == 5
      x = n
    }
  }
```

### `comparisons cannot be chained. Write a < b && b < c for a < b < c`

Join two comparisons with `&&`.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) {
-     require 1 < n < 5
+     require 1 < n && n < 5
      x = n
    }
  }
```

### `this expression is too long, or its parts are nested too deeply`

The parentheses are nested deeper than the reader follows, or a sum has many hundred parts. Give parts of the formula a name with `let`, or write `sum` over the members of an `enum`.

<!-- case:
  contract A {
    state x: UInt
    external f(n: UInt) {
-     x = «600|(|»n«600|)|»
+     x = (n)
    }
  }
-->

<!-- case:
  contract A {
    const c = 1
    state x: UInt
    external f() {
-     x = «600|c| + »
+     x = 600 * c
    }
  }
-->

### `1 / 10 is 0, because a quotient is rounded down. Multiply first: ETHER / 10`

`/` and `*` are computed from left to right, and a tenth is no whole number.

```diff
  contract A {
    const ETHER = 10^18
    state price: uint256
    constructor() {
-     price = 1 / 10 * ETHER
+     price = ETHER / 10
    }
  }
```

### `there are no fractions. Write 3 / 2 for 1.5, which rounds down, or count in smaller units`

Every number is a whole one. Mostly the amounts are in small units already, so a share of 1.5 % is `amount * 15 / 1000`.

```diff
  contract A {
-   external view fee(amount: UInt) = amount * 1.5 / 100
+   external view fee(amount: UInt) = amount * 15 / 1000
  }
```

### `there is no function max. Write if a > b then a else b`

Write the choice out.

```diff
  contract A {
    state x: UInt
    external f(a: uint256, b: uint256) {
-     x = max(a, b)
+     x = if a > b then a else b
    }
  }
```

### `there is no function min. Write if a < b then a else b`

Write the choice out.

```diff
  contract A {
    state x: UInt
    external f(a: uint256, b: uint256) {
-     x = min(a, b)
+     x = if a < b then a else b
    }
  }
```

### `address(…) has no meaning. 0x with 40 hexadecimal digits is an address, self is this contract and zero the empty address`

A type is not a function here. An address is written as `zero`, `self` or a number with 40 hexadecimal digits.

```diff
  contract A {
    state owner: address
    external f() {
-     owner = address(0)
+     owner = zero
    }
  }
```

### `unknown function keccak256, the language has no hash function yet`

The language has no hash and no check of signatures. A contract can ask another one for them, and then has to trust it.

```diff
  contract A {
    state root: bytes32
    external f(x: UInt) {
-     root = keccak256(x)
+     require x > 0
    }
  }
```

### `unknown function or transition worth, a transition is declared before it is used`

A transition stands above its first use.

```diff
  contract A {
    state x: UInt
+   transition worth(n: UInt) { return 2 * n }
    external f(n: uint128) {
      let w = worth(n)
      x = w
    }
-   transition worth(n: UInt) { return 2 * n }
  }
```

### `unknown function or transition worth, a transition is declared before it is used`

The same message comes if a transition stands inside of a formula. It can change the state, so it is a statement of its own.

```diff
  contract A {
    state x: UInt
    transition worth(n: UInt) { return 2 * n }
    external f(n: uint128) {
-     x = 1 + worth(n)
+     let w = worth(n)
+     x = 1 + w
    }
  }
```

### `unknown transition pay_out, a transition is declared before it is used`

A transition stands above its first use.

```diff
  contract A {
    state x: UInt
+   transition pay_out(n: UInt) { x = n }
    external f(n: uint256) { pay_out(n) }
-   transition pay_out(n: UInt) { x = n }
  }
```

### `double takes 1 argument, found 2`

The number of arguments is wrong.

```diff
  contract A {
    state x: UInt
    function double(n) = 2 * n
-   external f(a: uint128, b: uint128) { x = double(a, b) }
+   external f(a: uint128, b: uint128) { x = double(a + b) }
  }
```

### `argument n of double: expected a number, found a condition`

The type of an argument is wrong.

```diff
  contract A {
    state x: UInt
    function double(n: UInt) = 2 * n
-   external f(on: bool) { x = double(on) }
+   external f(on: bool) { x = double(if on then 1 else 0) }
  }
```

### `wrong argument to Deal`

The key of the record has another type.

```diff
  contract A {
    entity Deal(id: UInt) { price: UInt }
    state x: UInt
-   external f(who: address) { x = Deal(who).price }
+   external f(id: UInt) { x = Deal(id).price }
  }
```

### `a tuple can only be returned`

Several values in parentheses stand only behind `return`. A list has brackets.

```diff
  contract A {
    state x: UInt[2]
    external f() {
-     x = (1, 2) + 1
+     x = [2, 3]
    }
  }
```

### `` write `call` before an external call ``

`call` marks each place where other code runs.

```diff
  interface Feed { view price(): UInt }
  contract A {
    endpoint Source using Feed
    state feed: Source
    state x: UInt
    external f() {
-     x = feed.price()
+     x = call feed.price()
    }
  }
```

## Records and tables

### `an entity has one key. A relation has several, such as relation Deal(address, UInt) { … }`

A record has one key. A table with several keys is a `relation`.

```diff
  contract A {
-   entity Deal(seller: address, buyer: address) { price: UInt }
+   relation deal(address, address) { price: UInt }
  }
```

### `no comma stands behind the type of a field. It only joins names of the same type, as in a, b: UInt`

A space or a new line separates the fields.

```diff
  contract A {
-   entity Loan(id: UInt) { shares: UInt, debt: UInt }
+   entity Loan(id: UInt) { shares: UInt debt: UInt }
  }
```

### `an entity has no interface. Declare an endpoint, such as endpoint Source using …, and call Source(x) for a record x of Market`

The key of a record can be the address of another contract. `Source(m)` is then this contract.

```diff
  interface Feed { view price(): UInt }
  contract A {
+   endpoint Source using Feed
-   entity Market(at: address) using Feed { last: uint256 }
+   entity Market(at: address) { last: uint256 }
-   external f(m: Market) { m.last = call m.price() }
+   external f(m: Market) { m.last = call Source(m).price() }
  }
```

### `total is a field and has no keys, so write total without parentheses`

```diff
  contract A {
    state total: UInt
-   external f(n: UInt) { total() = n }
+   external f(n: UInt) { total = n }
  }
```

### `a key is one value, and address[2] is a list. Give the relation one key more for the place in the list`

A key is compared as a whole, and a list has no such comparison.

```diff
  contract A {
-   relation seats(address[2]): UInt
-   external f(a: address, n: UInt) { seats(a) = n }
+   relation seats(address, UInt): UInt
+   external f(a: address, n: UInt) { seats(a, 0) = n }
  }
```

### `a list or a text has a length from 1 to 65536, and not 0. More values are a relation with a number as its key`

A list stands in the calldata, the code or the storage as a whole, value by value.

```diff
  contract A {
    state x: UInt
-   external f(n: uint256[0]) { x = 1 }
+   external f(n: uint256[2]) { require n[0] <= n[1] x = n[1] }
  }
```

### `rate does not use low, so leave this let out`

A `let` in a `curve` is a part of its formula. One that the condition does not use would look like a limit.

```diff
  contract A {
    state x: UInt
    curve rate(a) = k {
-     let low = a / 2
      k * k <= a
    }
    external f(n: UInt) { require rate(n) >= 5 x = n }
  }
```

### `a relation has a key. Without one it is a field, such as state total: UInt`

```diff
  contract A {
-   relation total(): UInt
-   external f() { total() = 1 }
+   state total: UInt
+   external f() { total = 1 }
  }
```

### `a text cannot be a key. Use bytes32, or a number with the text in a field`

A key fits one word of the machine. `bytes32` holds up to 32 characters.

```diff
  contract A {
-   entity Deal(id: String[8]) { price: UInt }
+   entity Deal(id: bytes32) { price: UInt }
  }
```

### `the key of an entity needs a type`

The key has a type like each parameter.

```diff
  contract A {
-   entity Deal(id) { price: UInt }
+   entity Deal(id: UInt) { price: UInt }
  }
```

### `` uint8 sets no limit here. Write UInt, and state the limit in a `require` or an invariant ``

A key is a `UInt`, a `uint256`, an `address`, a `bytes32`, a `bool` or a member of an `enum`.

```diff
  contract A {
-   entity Deal(id: uint8) { price: UInt }
+   entity Deal(id: UInt) { price: UInt }
  }
```

### `a key stands in parentheses, as in Member(…)`

Square brackets hold only the member of an `enum`, or the place in a list.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
-   external view sharesOf(who: address) = Member[who].shares
+   external view sharesOf(who: address) = Member(who).shares
  }
```

### `Member is a whole record and not a value. Name one of its fields, such as Member.shares`

Name the key and the field, as in `Member(caller).shares`.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
    state x: UInt
-   external f() { x = Member }
+   external f() { x = Member(caller).shares }
  }
```

### `the field best holds a record of Member, so write Member(best).shares`

A field with the type of a record holds only its key. Write the record around it.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
    state best: Member
    state x: UInt
-   external f() { x = best.shares }
+   external f() { x = Member(best).shares }
  }
```

### `Member has no field share`

The record does not have this field.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
    external f() {
      let me = Member(caller)
-     me.share = 1
+     me.shares = 1
    }
  }
```

### `Member takes 1 argument, found 2`

A record is found by its one key.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
    state x: UInt
-   external f(a: address, b: address) { x = Member(a, b).shares }
+   external f(a: address, b: address) { x = Member(b).shares }
  }
```

### `wrong argument to Member`

The key has another type.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
    external f() {
-     let me = Member(5)
+     let me = Member(caller)
      me.shares = 1
    }
  }
```

### `limit has 2 keys`

A `relation` gets all its keys at once.

```diff
  contract A {
    relation limit(address, address): UInt
-   external f(to: address) { limit(to) = 1 }
+   external f(to: address) { limit(caller, to) = 1 }
  }
```

### `` Member is an entity. Only an invariant covers all its records, as in `each x: Member, …` ``

Nobody can go through all records in one call, because their number has no limit. A method names the records that it changes.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
-   external f() { each m in Member { m.shares = 0 } }
+   external f() { Member(caller).shares = 0 }
  }
```

## Methods and statements

### `the parameter a needs a type, such as a: UInt`

Each parameter of a method or a `transition` has a type of its own. The short form `a, b: address` exists only for fields, and only the parameters of a `function` or a `curve` can do without a type.

```diff
  contract A {
    state x: uint256
-   external f(a, b: address) {
+   external f(a: address, b: address) {
      require a != b
      x = 1
    }
  }
```

### `name the unknown with let first`

A search ends in a `let`, and the field gets the value from there.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
    external f(n: uint128) {
-     Member(caller).shares = max ? { 2 * n >= n }
+     let half = max ? { 2 * half <= n }
+     Member(caller).shares = half
    }
  }
```

### `a search with ? cannot stand inside of an expression. It is a statement of its own in the body of a method or transition, such as let x = max ? { … }, and the expression then uses x`

The search is a statement of its own, and the formula or the `return` uses its name.

```diff
  contract A {
    external view f(n: uint128): UInt {
-     return 1 + max ? { 2 * n >= n }
+     let half = max ? { 2 * half <= n }
+     return 1 + half
    }
  }
```

### `` `?` needs a name and a condition ``

Behind `max ?` and `min ?` stands the condition that the number has to satisfy. The name in it is that of the `let`.

```diff
  contract A {
    external view f(n: uint128): UInt {
-     let half = max ?
+     let half = max ? { 2 * half <= n }
      return half
    }
  }
```

### `a chosen number needs no type`

The type is always a number without a limit.

```diff
  contract A {
    external view f(n: uint128): UInt {
-     let half: UInt = max ? { 2 * half <= n }
+     let half = max ? { 2 * half <= n }
      return half
    }
  }
```

### `only a number can be unknown`

`= ?` leaves a number to the invariants. A `bool` or an address is written out.

```diff
  contract A {
    state on: bool
    state x: UInt
    external f() {
-     on = ?
+     on = x > 0
    }
  }
```

### `an invariant is a promise of the contract and stands outside of its methods. The condition of a chosen value stands behind the choice, such as x = max ? { x * x <= n }`

A condition for a single call is a `require`. A condition that chooses a number stands in the braces behind `?`.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) {
-     invariant x * x <= n
-     x = max ?
+     x = max ? { x * x <= n }
    }
  }
```

### `a chosen number needs a name`

`_` stands for a result that nobody needs, and a number that is chosen by a condition is used at least in this condition.

```diff
  contract A {
    state x: uint256
    external f(n: uint256) {
-     let _ = min ? { 2 * n <= 5 * n }
+     let k = min ? { 2 * k >= n }
+     x = k
    }
  }
```

### `this statement has no effect`

A value stands alone, without an assignment or a call. Often the `=` is missing.

```diff
  contract A {
    state x: UInt
    external f() {
-     x
+     x = 1
    }
  }
```

### `a field changes with +=, -= or =, as in x += 1`

There is no `++`, `--`, `*=` or `/=`.

```diff
  contract A {
    state x: UInt
    external f() {
-     x++
+     x += 1
    }
  }
```

### `a field changes with +=, -= or =, as in x = x * 2`

```diff
  contract A {
    state x: UInt
    external f() {
-     x *= 2
+     x = x * 2
    }
  }
```

### `the language has no loop with a counter. A line for every member of a set begins with each`

`each` goes through the members of an `enum` or a list. What a loop searches for is usually a number with a property, and [the compiler finds it](reference/unknowns.md).

```diff
  contract A {
    enum Coin { DAI, USDC }
    state x: UInt[Coin]
    external f() {
-     for i in 0..2 { x[i] = 1 }
+     each i in Coin { x[i] = 1 }
    }
  }
```

### `a return inside each`

`each` changes every member and ends then. For a sum over the members there is `sum`.

```diff
  contract A {
    enum Coin { DAI, USDC }
    state x: UInt[Coin]
    external view f(): UInt {
-     each i in Coin { return x[i] }
+     return sum i in Coin { x[i] }
    }
  }
```

### `nothing can follow return`

The statements below a `return` would never run.

```diff
  contract A {
    state x: UInt
    external f(n: UInt): UInt {
-     return n
      x = 1
+     return n
    }
  }
```

### `f does not return a value on every path`

If one way through a method returns a value, all have to.

```diff
  contract A {
    state x: UInt
    external f(n: UInt): UInt {
      if n > 5 { return 1 }
+     return 0
    }
  }
```

### `different return types`

All `return` of a method have the same type.

```diff
  contract A {
    external view f(n: UInt) {
      if n > 5 { return 1 }
-     return true
+     return 0
    }
  }
```

### `the branches return different types`

Both branches return a value of the same type.

```diff
  contract A {
    external view f(n: UInt) {
-     if n > 5 { return 1 } else { return false }
+     if n > 5 { return 1 } else { return 0 }
    }
  }
```

### `the returned values do not match the declared types`

Behind the parentheses of the method stands another type than that of the value.

```diff
  contract A {
    state owner: address
-   external view f(): UInt { return owner }
+   external view f(): address { return owner }
  }
```

### `2 names for 1 value`

The right side has only one value.

```diff
  contract A {
    state x: UInt
    transition half(n: UInt) { return (n / 2, n % 2) }
    external f(n: uint256) {
-     let (a, b) = n / 2
+     let (a, b) = half(n)
      x = a + b
    }
  }
```

### `nobody uses left. Remove this line, or write a require if it is a condition`

The name does nothing for the result, but the call would revert where `a - b` has no value. Say that as a condition.

```diff
  contract A {
    state x: uint256
    external f(a: uint256, b: uint256) {
-     let left = a - b
+     require a >= b
      x = b
    }
  }
```

### `nobody uses fee. Write _ in its place`

The line has an effect or more results, so it stays. `_` says that this one does not matter.

```diff
  contract A {
    state x: uint256
    transition split(n: UInt) { return (n - n / 100, n / 100) }
    external f(n: uint256) {
-     let (rest, fee) = split(n)
+     let (rest, _) = split(n)
      x = rest
    }
  }
```

### `nobody uses the result of onlyOwner. Write require onlyOwner(…), or let _ = onlyOwner(…) if it does not matter`

The transition only says whether the condition holds. The line alone lets everybody pass.

```diff
  contract A {
    state owner: address
    state fee: uint256
    transition onlyOwner() { return caller == owner }
    external f(n: uint256) {
-     onlyOwner()
+     require onlyOwner()
      fee = n
    }
  }
```

### `nobody uses the result of half. Give it a name with let, or write let _ = half(…) if it does not matter`

A transition can change fields and return something as well. `let _` says that only the changes matter.

```diff
  contract A {
    state x: uint256
    transition half() {
      let rest = x % 2
      x = x / 2
      return rest
    }
    external f() {
-     half()
+     let _ = half()
    }
  }
```

### `nobody uses the answer of transfer. Write require call asset.transfer(…), or let _ = call asset.transfer(…) if it does not matter`

A token can refuse a transfer with the answer `false`, and the method would go on.

```diff
  interface IToken { transfer(to: address, amount: UInt): bool }
  contract A {
    endpoint Asset using IToken
    state asset: Asset
    constructor(a: Asset) { asset = a }
    external f(n: UInt) {
-     call asset.transfer(caller, n)
+     require call asset.transfer(caller, n)
    }
  }
```

### `1 name for 2 values`

The right side has two values, and each gets a name, or `_` if nobody needs it.

```diff
  contract A {
    state x: UInt
    transition half(n: UInt) { return (n / 2, n % 2) }
    external f(n: uint256) {
-     let a = half(n)
+     let (a, _) = half(n)
      x = a
    }
  }
```

### `expected one value`

The transition returns two values. Take them apart with `let`.

```diff
  contract A {
    state x: UInt
    transition half(n: UInt) { return (n / 2, n % 2) }
    external f(n: uint256) {
-     x = half(n)
+     let (a, _) = half(n)
+     x = a
    }
  }
```

### `each member needs one value`

A body behind `sum` or in a list ends with a value on each way.

```diff
  contract A {
    enum Coin { DAI, USDC }
    state x: uint256[Coin]
    external f() {
      let next = each i in Coin {
        let y = x[i] / 2
+       return y
      }
      x = next
    }
  }
```

### `a member of a family returns only at its end`

Such a body has one `return`, in its last line. Write the choice into it.

```diff
  contract A {
    enum Coin { DAI, USDC }
    state x: UInt[Coin]
    external f() {
      let next = each i in Coin {
-       if i == 1 { return 0 }
-       return 5
+       return if i == 1 then 0 else 5
      }
      x = next
    }
  }
```

### `a view cannot change anything`

A method with `view` changes nothing, also not through a transition.

```diff
  contract A {
    state x: UInt
-   external view f() { x = 1 }
+   external f() { x = 1 }
  }
```

### `a constructor returns nothing`

Nobody can receive the value.

```diff
  contract A {
    state x: UInt
    constructor() {
      x = 1
-     return 1
    }
  }
```

### `second constructor`

A contract has one constructor.

```diff
  contract A {
    state x: UInt
    constructor() { x = 1 }
-   constructor(n: UInt) { x = n }
  }
```

### `second receive`

A contract has one `receive()` or one `receive any()`.

```diff
  contract A {
    receive() { }
-   receive() { require paid > 0 }
  }
```

### `receive() is the name for ether without calldata, so this method needs another name`

The report and the gas bounds use `receive()` for a plain payment. A method with arguments can have this name.

```diff
  contract A {
    state x: UInt
    external look(): UInt { return x }
    abi {
-     look as receive()
+     look as received()
    }
  }
```

### `method f(uint256) is declared twice`

Two methods have the same name and the same types. With other types they could share the name.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) { x = n }
-   external f(m: UInt) { x = m }
+   external g(m: UInt) { x = m }
  }
```

### `there are too many statements here, or they are nested too deeply`

A block holds about 500 statements, and as many can be nested. Put a part of them into a transition.

<!-- case:
  contract A {
    state x: UInt
    external f(n: UInt) {
-     «520|if n > % {| » x = 1 «520|}| »
+     if n > 520 { x = 1 }
    }
  }
-->

<!-- case:
  contract A {
    state x: UInt
    external f(n: UInt) {
-     «520|require n > %|\n»
+     require n > 520
      x = 1
    }
  }
-->

## Events, errors and reverts

### `unknown event Paid`

An event is declared in the contract before a method can emit it.

```diff
  contract A {
+   event Paid(uint256)
    external f(n: UInt) { emit Paid(n) }
  }
```

### `Paid takes 2 arguments, found 1`

The number of values is that of the declaration.

```diff
  contract A {
    event Paid(address, uint256)
-   external f(n: UInt) { emit Paid(n) }
+   external f(n: UInt) { emit Paid(caller, n) }
  }
```

### `at most three indexed values`

The EVM has room for three indexed values. The others travel in the data.

```diff
  contract A {
    event Paid(address, address, UInt, UInt)
    abi {
-     event Paid(indexed address, indexed address, indexed uint256, indexed uint256)
+     event Paid(indexed address, indexed address, indexed uint256, uint256)
    }
  }
```

### `the abi section says which values an event indexes, such as event Paid(indexed address, uint256)`

The first three addresses are indexed without a word. For any other choice, write the event with its ABI types into the `abi` section.

```diff
  contract A {
-   event Listed(id: indexed UInt, seller: indexed address)
+   event Listed(id: UInt, seller: address)
+   abi { event Listed(indexed uint256, indexed address) }
  }
```

### `an indexed value has to fit one word`

The log would keep only the hash of a longer value, and the value would be lost.

```diff
  contract A {
    enum Side { left, right }
    event Moved(UInt[Side])
    abi {
-     event Moved(indexed uint256[2])
+     event Moved(uint256[2])
    }
  }
```

### `event Paid is declared twice`

Two events have the same name.

```diff
  contract A {
    event Paid(address)
-   event Paid(address, uint256)
+   event PaidMore(address, uint256)
  }
```

### `error Small is declared twice`

Two errors have the same name, also if their values differ.

```diff
  contract A {
    error Small(uint256)
-   error Small(address)
+   error SmallFor(address)
  }
```

### `unknown error Small`

An error is declared before a `require` can use it. A text in quotes needs no declaration.

```diff
  contract A {
+   error Small(uint256)
    external f(n: UInt) { require n > 5 else Small(n) }
  }
```

### `` `else invalid` describes code that exists already. The compiler never writes INVALID ``

Some old contracts end a call with the instruction INVALID, which takes all gas. A specification of such a contract can say so, but a new contract does not need it: without `else` the call reverts without data and keeps the rest of the gas.

```diff
  contract A {
    state last: UInt
-   external set(n: UInt) { require n > last else invalid last = n }
+   external set(n: UInt) { require n > last last = n }
  }
```

### `expected {`

Braces stand around each branch, also around a single statement.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) {
-     if n > 5 x = 1
+     if n > 5 { x = 1 }
    }
  }
```

## Calls, ether and other contracts

### `expected (`

Ether leaves with `send(receiver, amount)`.

```diff
  contract A {
    external payable f() {
-     send paid to caller
+     send(caller, paid)
    }
  }
```

### `expected of`

`receive n of coin` takes tokens from the caller. The word behind `of` is the token.

```diff
  interface Token { transferFrom(from: address, to: address, amount: UInt): bool }
  contract A {
    endpoint Coin using Token
    state coin: Coin
    external f(n: UInt) {
-     receive n from caller
+     receive n of coin
    }
  }
```

### `expected call peer.method(…)`

A call names the method and its arguments.

```diff
  interface Feed { view price(): UInt }
  contract A {
    endpoint Source using Feed
    state feed: Source
    state x: UInt
    external f() {
-     x = call feed
+     x = call feed.price()
    }
  }
```

### `expected an endpoint`

An address alone does not say which methods stand behind it. `Source(feed)` says it.

```diff
  interface Feed { view price(): UInt }
  contract A {
    endpoint Source using Feed
    state x: UInt
    external f(feed: address) {
-     x = call feed.price()
+     x = call Source(feed).price()
    }
  }
```

### `Member has no interface`

Only an `endpoint` has methods. The fields of a record are read without a call.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
    state x: UInt
    external f() {
-     x = call Member(caller).price()
+     x = Member(caller).shares
    }
  }
```

### `Source has no method cost with 0 arguments`

The interface has no method with this name and as many arguments.

```diff
  interface Feed { view price(): UInt }
  contract A {
    endpoint Source using Feed
    state feed: Source
    state x: UInt
    external f() {
-     x = call feed.cost()
+     x = call feed.price()
    }
  }
```

### `unknown interface Feed`

The interface stands above the contract or in an imported file.

```diff
+ interface Feed { view price(): UInt }
  contract A {
    endpoint Source using Feed
    state feed: Source
    state x: UInt
    external f() { x = call feed.price() }
  }
```

### `interface Feed is declared twice`

Two interfaces have the same name.

```diff
  interface Feed { view price(): UInt }
- interface Feed { view cost(): UInt }
+ interface Costs { view cost(): UInt }
  contract A { state x: UInt }
```

### `a view cannot call price`

A method with `view` calls only methods that the interface calls `view`, since any other could change something.

```diff
  interface Feed {
-   price(): UInt
+   view price(): UInt
  }
  contract A {
    endpoint Source using Feed
    state feed: Source
    external view f(): UInt { let p = call feed.price() return p }
  }
```

### `deposit does not accept ether`

Ether goes only to a method that the interface calls `payable`.

```diff
  interface Weth {
-   deposit()
+   payable deposit()
  }
  contract A {
    endpoint Wrapped using Weth
    state weth: Wrapped
    external payable f() { call weth.deposit() value paid }
  }
```

### `there is no external method g that could stay open during the call`

Behind `during` stand methods of this contract. They stay open while the other contract runs.

```diff
  interface Feed { price(): UInt }
  contract A {
    endpoint Source using Feed
    state feed: Source
    state x: UInt
    external view now_() = x
-   external f() { x = call feed.price() during (g) }
+   external f() { x = call feed.price() during (now_) }
  }
```

### `unknown contract B. A contract can create only those that are declared before it or imported, so never itself, also not through others`

The bytes of the created contract stand in the code of this one, so it has to exist first.

```diff
+ contract B { state y: UInt }
  contract A {
    state last: address
    external f() { last = create B() }
  }
```

### `a view needs no during, because the other views stay open anyway`

While a view asks another contract, every method that changes something is closed, and every view is open.

```diff
  interface Feed { view price(): UInt }
  contract A {
    endpoint Source using Feed
    state feed: Source
    external view g() = 1
    external view f() {
-     let p = call feed.price() during (g)
+     let p = call feed.price()
      return p
    }
  }
```

### `a view cannot create a contract`

A new contract is a change.

```diff
  contract B { state y: UInt }
  contract A {
-   external view f() { let b = create B() return b }
+   external f() { let b = create B() return b }
  }
```

### `B does not accept ether`

Ether goes along with a creation only if the constructor is `payable`.

```diff
  contract B {
    state y: UInt
-   constructor() { y = 1 }
+   constructor() payable { y = 1 }
  }
  contract A {
    state last: address
    external payable f() { last = create B() value paid }
  }
```

### `an arbitrary address is not a certified Source`

A `certified` endpoint is a contract whose package was checked with this one. The constructor takes it with the type of the endpoint, and the report names what has to be true of the contract that you pass.

```diff
  interface Feed { view price(): UInt }
  contract Oracle { external view price(): UInt { return 5 } }
  contract A {
    endpoint Source using Feed certified Oracle
    state feed: Source
-   constructor(a: address) { feed = Source(a) }
+   constructor(a: Source) { feed = a }
  }
```

### `a caller cannot supply a certified Source`

Anybody could pass any address to a method. Only the constructor sets a `certified` endpoint.

```diff
  interface Feed { view price(): UInt }
  contract Oracle { external view price(): UInt { return 5 } }
  contract A {
    endpoint Source using Feed certified Oracle
    state feed: Source
    constructor(a: Source) { feed = a }
-   external f(a: Source) { feed = a }
  }
```

### `there is no assumption Sane of Feed`

Behind `assumed` stands the name of an `assumption` of this interface.

```diff
  interface Feed { view price(): UInt }
+ assumption Sane of Feed { price() > 0 }
  contract A {
    endpoint Source using Feed assumed Sane
    state feed: Source
  }
```

### `a condition of an assumption speaks about an answer of Feed`

An assumption limits what the other contract can answer. This condition has no answer in it.

```diff
  interface Feed { view price(): UInt }
- assumption Sane of Feed { 5 > 0 }
+ assumption Sane of Feed { price() > 0 }
  contract A { state x: UInt }
```

### `Feed has no method price with 1 arguments`

The interface has no method with this name and as many arguments.

```diff
  interface Feed { view price(): UInt }
- assumption Sane of Feed { price(a) > 0 }
+ assumption Sane of Feed { price() > 0 }
  contract A { state x: UInt }
```

### `write names for the arguments of price`

The names stand for all arguments that a call can have. A single argument is singled out by a condition.

```diff
  interface Feed { view price(coin: UInt): UInt }
- assumption Sane of Feed { price(1) > 0 }
+ assumption Sane of Feed { coin != 1 || price(coin) > 0 }
  contract A { state x: UInt }
```

### `one condition of an assumption speaks about one answer`

An assumption says something about each answer by itself, and the other contract can change between two calls.

```diff
  interface Feed { view price(coin: UInt): UInt }
- assumption Sane of Feed { price(a) == price(b) }
+ assumption Sane of Feed { price(a) <= 10^30 }
  contract A { state x: UInt }
```

### `price does not return one value`

Only a method with one result can stand in an assumption.

```diff
  interface Feed { view price(): (UInt, UInt) }
- assumption Sane of Feed { price() > 0 }
  contract A { state x: UInt }
```

### `an assumption speaks only about the arguments and the answer of one call`

The time, the caller and the fields of a contract cannot stand in it. Such a condition is a `require` below the call.

```diff
  interface Feed { view price(): uint256 }
- assumption Sane of Feed { price() > now }
+ assumption Sane of Feed { price() > 0 }
  contract A { state x: UInt }
```

### `no answer of price() was found that obeys Sane`

An assumption that no answer fulfils would prove anything. The answer here is a `uint8`, so it is never above 255.

```diff
  interface Feed { view price(): uint8 }
- assumption Sane of Feed { price() > 300 }
+ assumption Sane of Feed { price() > 200 }
  contract A { state x: UInt }
```

### `unknown interface Feeds`

Behind `of` stands the name of an interface.

```diff
  interface Feed { view price(): UInt }
- assumption Sane of Feeds { price() > 0 }
+ assumption Sane of Feed { price() > 0 }
  contract A { state x: UInt }
```

### `assumption Sane is declared twice`

Two assumptions have the same name.

```diff
  interface Feed { view price(): UInt }
  assumption Sane of Feed { price() > 0 }
- assumption Sane of Feed { price() < 10^30 }
+ assumption Low of Feed { price() < 10^30 }
  contract A { state x: UInt }
```

## Invariants

### `expected a condition`

An invariant is a condition and not a number.

```diff
  contract A {
    state x: UInt
-   invariant x + 1
+   invariant x <= 10
  }
```

### `a sum over records stands in an invariant, alone on one side of ==, as in sum(Member.shares) == total, or alone before <= self.balance. For a limit, keep the sum in a field and limit that field, total <= 100`

A sum over records is one side of an equation. The code keeps the other side up to date, and a limit is stated about that. If a sum over an `enum` stands around a sum over records, change their order: `sum a in address { sum s in Side { … } }`.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
    state total: UInt
-   invariant sum(Member.shares) <= 100
+   invariant sum(Member.shares) == total
+   invariant total <= 100
  }
```

The sum also stands alone before `<= self.balance`. If the contract owes something else as well, keep the sum in a field and add to that field:

```diff
  contract A {
    entity Member(who: address) { deposit: UInt }
    state held: UInt
    state fees: UInt
-   invariant sum(Member.deposit) + fees <= self.balance
+   invariant sum(Member.deposit) == held
+   invariant held + fees <= self.balance
  }
```

### `every t that nobody has written to would count in this sum. Multiply by one of its fields, or count only where one of them is not zero`

There is a record for every value of the key, also for keys that nobody has used. Their fields are zero, so here all unused tokens would belong to the owner zero.

```diff
  contract A {
    entity Owner(who: address) { count: uint256 }
    entity Token(id: uint256) { owner: address }
-   invariant each o: Owner, sum t in Token { if t.owner == o then 1 else 0 } == o.count
+   invariant each o: Owner, sum t in Token { if t.owner == o && t.owner != zero then 1 else 0 } == o.count
  }
```

### `for a p that nobody has written to this has no value, because it divides by zero or subtracts too much`

All fields of an unused record are zero. A choice gives it a value.

```diff
  contract A {
    entity Pool(id: uint256) { assets, shares: uint256 }
    state total: uint256
-   invariant sum p in Pool { p.assets / p.shares } == total
+   invariant sum p in Pool { if p.shares == 0 then 0 else p.assets / p.shares } == total
  }
```

### `with 0 for every key this has no value, because it divides by zero or subtracts too much`

A sum over `k` has a summand for every `k`, also for `0`. If one of them has no value, the sum has none, and the invariant is false in every state. A choice gives it a value.

```diff
  contract A {
    entity Pool(id: uint256) { total: uint256 }
    relation units(Pool, uint256): uint256
-   invariant each p: Pool, sum k in uint256 { units(p, k) * (10 / k) } == p.total
+   invariant each p: Pool, sum k in uint256 { units(p, k) * (if k == 0 then 0 else 10 / k) } == p.total
  }
```

### `Pool.price is the same for every a, so it does not belong into the sum. Write it on the other side of ==`

A change of the price would change all summands at once.

```diff
  contract A {
    entity Pool(id: uint256) { price, worth: uint256 }
    relation units(Pool, address): uint256
-   invariant each p: Pool, sum a in address { units(p, a) * p.price } == p.worth
+   invariant each p: Pool, sum a in address { units(p, a) } == p.worth
  }
```

### `next has keys of another type than t`

Behind `in` stands the type that the key has in the declaration. Here the sum would leave out the entries from 256 on.

```diff
  contract A {
    relation next(uint256): uint256
    state total: uint256
-   invariant sum t in uint8 { next(t) } == total
+   invariant sum t in uint256 { next(t) } == total
  }
```

### `next is read at a key that is computed from t. Inside of a sum the key is the name itself`

The sum looks at one record at a time.

```diff
  contract A {
    relation next(uint256): uint256
    state total: uint256
-   invariant sum t in uint256 { next(t + 1) } == total
+   invariant sum t in uint256 { next(t) } == total
  }
```

### `expected a table or Entity.field inside sum`

Inside of `sum` stands a field of an entity, or a relation.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
    state total: UInt
-   invariant sum(Member.share) == total
+   invariant sum(Member.shares) == total
  }
```

### `only numbers have a sum`

Addresses and conditions have no sum.

```diff
  contract A {
    entity Member(who: address) { shares: UInt joined: bool }
    state total: UInt
-   invariant sum(Member.joined) == total
+   invariant sum(Member.shares) == total
  }
```

### `unknown type Members`

Behind the colon stands the name of an entity, or the type of a key such as `address`.

```diff
  contract A {
    entity Member(who: address) { shares: UInt }
-   invariant each m: Members, m.shares <= 100
+   invariant each m: Member, m.shares <= 100
  }
```

### `` Coin is an enum, write `each c in Coin { … }` ``

The members of an `enum` are finite. Their rule has `in` and braces.

```diff
  contract A {
    enum Coin { DAI, USDC }
    state held: UInt[Coin]
-   invariant each c: Coin, held[c] <= 100
+   invariant each c in Coin { held[c] <= 100 }
  }
```

### `position is a relation. Name its keys instead, as in each a: address, b: address, position(a, b) <= 100`

An entry of a `relation` has several keys, and each one gets a name.

```diff
  contract A {
    relation position(address, address): UInt
-   invariant each p: position, p <= 2^128
+   invariant each a: address, b: address, position(a, b) <= 2^128
  }
```

### `one each covers all names, as in each a: A, b: B, …`

```diff
  contract A {
    relation position(address, address): UInt
-   invariant each a: address, each b: address, position(a, b) <= 100
+   invariant each a: address, b: address, position(a, b) <= 100
  }
```

### `the names behind each stand in another order, or with other types, than the keys of position`

```diff
  contract A {
    entity Pool(id: UInt) { total: UInt }
    relation position(Pool, address): UInt
-   invariant each who: address, p: Pool, position(p, who) <= 100
+   invariant each p: Pool, who: address, position(p, who) <= 100
  }
```

### `Source is not an entity`

`each` goes over entities. An endpoint or a type is none.

```diff
  interface Feed { view price(): UInt }
  contract A {
    endpoint Source using Feed
    entity Member(who: address) { shares: UInt }
-   invariant each s: Source, s != zero
+   invariant each m: Member, m.shares <= 100
  }
```

### `a rule about two records cannot be written yet, only one about the entries of a table with the keys b, a. A field between the records can help, as in each a: A, a.x <= most and each b: B, most <= b.y`

The proof compares each record with a field and not with every other record. Several names behind `each` are the keys of one `relation`.

```diff
  contract A {
    entity Bid(who: address) { price: UInt }
    entity Ask(who: address) { price: UInt }
+   state middle: UInt
-   invariant each b: Bid, a: Ask, b.price <= a.price
+   invariant each b: Bid, b.price <= middle
+   invariant each a: Ask, middle <= a.price || a.price == 0
  }
```

### `an invariant depends only on the fields of the contract, and now is not one of them`

The time goes on without a call, so an invariant about it could break by itself. State it as a condition of the methods that need it.

```diff
  contract A {
    state start: UInt
-   invariant start <= now
    external f() {
+     require start <= now
      start = 5
    }
  }
```

### `an invariant about the ether of a contract has the form amount <= self.balance. Anybody can send ether to it without a call, so it can always have more`

So an upper limit, an equation or `<` cannot be kept. Say how much the contract has at least.

```diff
  contract A {
    state held: UInt
-   invariant held == self.balance
+   invariant held <= self.balance
    external payable put() { held += paid }
  }
```

<!-- case:
  contract A {
    state held: UInt
-   invariant self.balance <= held + «100|2^128»
+   invariant held <= self.balance
  }
-->

### `the ether has to cover what the contract owes to all of them together, so this line has no each. Write the sum, as in sum(Member.deposit) <= self.balance`

Two members with 5 wei each could both be covered by the same 5 wei.

```diff
  contract A {
    entity Member(who: address) { deposit: UInt }
-   invariant each m: Member, m.deposit <= self.balance
+   invariant sum(Member.deposit) <= self.balance
  }
```

### `a second invariant about self.balance. Both could hold while the ether covers only one of them. Write one line with everything that the contract owes, as in held + fees <= self.balance`

```diff
  contract A {
    state held, fees: UInt
-   invariant held <= self.balance
-   invariant fees <= self.balance
+   invariant held + fees <= self.balance
  }
```

### `the amount that self.balance covers depends only on the fields of the contract, and paid is not one of them`

The invariant holds between two calls too, when nobody pays.

```diff
  contract A {
    state held: UInt
-   invariant held + paid <= self.balance
+   invariant held <= self.balance
    external payable put() { held += paid }
  }
```

### `an invariant about self.balance does not go together with upgrades yet`

The next version could spend the ether. Keep the total in a field and compare it with the records.

```diff
  contract A {
    state manager: address
    state held: UInt
    upgradeable by manager
-   invariant held <= self.balance
+   invariant held <= 2^128
  }
```

### `a property says nothing about self.balance. The contract itself can, as invariant amount <= self.balance`

Only the proof of the bytecode knows how much each payment takes away.

```diff
@@ B.hence @@
  contract B {
    state held: UInt
+   invariant held <= self.balance
    external payable put() { held += paid }
  }
@@ A.hence @@
  import "B.hence"
- property Covered of B { held <= self.balance }
+ property Grows of B { nondecreasing(held) }
```

### `nondecreasing compares one exact fraction, but a division inside of it rounds. Write a * c / b for a / b * c, and a / (b * c) for a / b / c`

A quotient inside of the fraction is a rounded number. Rounding can then hide a loss or show one that does not exist.

```diff
  contract A {
    state assets, supply: UInt
-   invariant nondecreasing(assets / supply * 10)
+   invariant nondecreasing(assets * 10 / supply)
  }
```

### `too many bindings`

A `curve` has at most 63 `let` before its equation.

<!-- case:
  contract A {
    state x: UInt
    curve root(a) = r {
-     «64|let y% = a + %|\n»
+     «63|let y% = a + %|\n»
      r^2 >= a + «63|y%| + »
    }
    external f(n: UInt) { require root(n) <= 5 x = 1 }
  }
-->

### `compare level(…) with a number`

A `curve` is a number and no condition.

```diff
  contract A {
    state x, y: UInt
    curve level(a, b) = k { k * k >= a * b }
-   invariant level(x, y)
+   invariant level(x, y) <= 100
  }
```

### `the curve level needs a condition with >= or <= that holds from the described number on, such as r^2 >= a for the root of a`

A `curve` describes a number by a condition that is false below it and true from there on. With `==` the reader could not know on which side of the number the condition holds.

```diff
  contract A {
    state x, y: UInt
-   curve level(a, b) = k { a * b == k * k }
+   curve level(a, b) = k { k * k >= a * b }
    invariant level(x, y) <= 100
  }
```

## The abi section

### `seats is a list of 3 values. Name one, such as seats[0], or use an enum in place of the length`

A view of a field with an `enum` in its type gets the member as its argument. In the ABI this is a number, as for a public array in Solidity.

```diff
  contract A {
+   enum Seat { first, second, third }
-   state seats: address[3]
+   state seats: address[Seat]
    abi { view seats }
  }
```

### `uint256 cannot travel as address`

The type in the `abi` section says how a value travels. A number travels as `uint8` to `uint256`, `int8` to `int256` or `bytes1` to `bytes32`, and an address only as `address`.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) { x = n }
    abi {
-     f(address)
+     f(uint128)
    }
  }
```

### `the abi section lists another number of values`

The section lists as many results as the method returns.

```diff
  contract A {
    state x: UInt
    external f(n: UInt): UInt { x = n return n }
    abi {
-     f(uint256): (uint256, uint256)
+     f(uint256): uint256
    }
  }
```

### `there is no f with 2 values`

The section lists methods with the number of their parameters.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) { x = n }
    abi {
-     f(uint256, uint256)
+     f(uint256)
    }
  }
```

### `there is no event Paid with 1 values`

The section lists events with the number of their values.

```diff
  contract A {
    event Paid(address, UInt)
    abi {
-     event Paid(indexed address)
+     event Paid(indexed address, uint256)
    }
  }
```

### `abi line f with 1 values is declared twice`

One line for each method is enough.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) { x = n }
    abi {
      f(uint128)
-     f(uint256)
    }
  }
```

### `expected upgrade`

`NAME(address) = upgrade` gives a name to the method that upgrades. No other method has another name outside than inside.

```diff
  contract A {
    state x: UInt
    external f(n: UInt) { x = n }
    abi {
-     g(uint256) = f
+     f(uint256)
    }
  }
```

## Upgrades

### `nothing says who may upgrade A`

The section names the method that upgrades, but the contract has no `upgradeable by`.

```diff
  contract A {
    state manager: address
    constructor() { manager = caller }
+   upgradeable by manager
    abi { replace(address) = upgrade }
  }
```

### `the method that upgrades takes one address and returns nothing`

Its one argument is the address of the new code.

```diff
  contract A {
    state manager: address
    constructor() { manager = caller }
    upgradeable by manager
-   abi { replace(address, uint256) = upgrade }
+   abi { replace(address) = upgrade }
  }
```

### `the method that upgrades has a name of its own, as in install(address) = upgrade`

The constructor runs only once, when the contract is created.

```diff
  contract A {
    state boss: address
    upgradeable by boss
    abi {
-     constructor(address) = upgrade
+     install(address) = upgrade
    }
  }
```

### `the method that upgrades has no name in the source, so write install(address) = upgrade`

Its line in the `abi` section is all that the source says about this method. So there is nothing that `as` could rename.

```diff
  contract A {
    state boss: address
    upgradeable by boss
    abi {
-     setCode as install(address) = upgrade
+     install(address) = upgrade
    }
  }
```

### `second upgradeable`

One line says who may upgrade.

```diff
  contract A {
    state manager: address
    constructor() { manager = caller }
    upgradeable by manager
-   upgradeable by zero
  }
```

### `who may upgrade depends only on the fields of the contract, and caller is not one of them`

The rule is an address that the contract stores. The method compares it with the caller by itself.

```diff
  contract A {
    state manager: address
    constructor() { manager = caller }
-   upgradeable by caller
+   upgradeable by manager
  }
```

### `upgradeTo(address) is declared twice`

The method that upgrades has the name `upgradeTo`. Rename yours, or give the other one a name in the `abi` section.

```diff
  contract A {
    state manager: address
    constructor() { manager = caller }
    upgradeable by manager
-   external upgradeTo(next: address) { manager = next }
+   external hand(next: address) { manager = next }
  }
```

### `B does not say who may upgrade it`

Only a contract with `upgradeable by` can be replaced later.

```diff
  contract B {
    state x: UInt
    state manager: address
    constructor() { manager = caller }
+   upgradeable by manager
  }
  contract A {
    state x: UInt
    upgrade from B { x = old.x }
  }
```

### `second upgrade`

One section says what all fields start with.

```diff
  contract B { state x: UInt state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: UInt
    upgrade from B { x = old.x }
-   upgrade from B { x = 0 }
  }
```

### `A cannot be its own old version`

The old version has a name of its own. Its source stands above the new one or in an imported file.

```diff
+ contract B { state x: UInt state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: UInt
-   upgrade from A { x = old.x }
+   upgrade from B { x = old.x }
  }
```

### `unknown contract C`

The old version stands above the new one or in an imported file.

```diff
  contract B { state x: UInt state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: UInt
-   upgrade from C { x = old.x }
+   upgrade from B { x = old.x }
  }
```

### `the upgrade does not say what y starts with`

Every field of the new version gets a value in the section, also if it is 0.

```diff
  contract B { state x: UInt state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x, y: UInt
    upgrade from B {
      x = old.x
+     y = 0
    }
  }
```

### `unknown field y`

The left side is a field of the new version.

```diff
  contract B { state x: UInt state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: UInt
    upgrade from B {
      x = old.x
-     y = 0
    }
  }
```

### `line of the upgrade for x is declared twice`

Each field has one line.

```diff
  contract B { state x: UInt state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: UInt
    upgrade from B {
      x = old.x
-     x = 0
    }
  }
```

### `expected a field`

The left side is a whole field, without brackets. One line sets all members of a list.

```diff
  contract B { state x: UInt state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: UInt[2]
    upgrade from B {
-     x[0] = old.x
+     x = 0
    }
  }
```

### `unknown name old.y`

Behind `old.` stands a field of the old version.

```diff
  contract B { state x: UInt state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: UInt
    upgrade from B {
-     x = old.y
+     x = old.x
    }
  }
```

### `an upgrade depends only on the fields of the contract, and now is not one of them`

The values come from the old fields and from constants.

```diff
  contract B { state x: UInt state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: UInt
    upgrade from B {
-     x = now
+     x = old.x
    }
  }
```

### `Member.points has a value for each key, so it starts with a whole field old.x or with 0`

The records cannot be changed one by one, because their number has no limit. They keep their values or begin with 0.

```diff
  contract B {
    entity Member(who: address) { points: UInt }
    state boss: address constructor() { boss = caller } upgradeable by boss
  }
  contract A {
    entity Member(who: address) { points: UInt }
    upgrade from B {
-     Member.points = 2 * old.Member.points
+     Member.points = old.Member.points
    }
  }
```

### `B has no field Member.score`

Behind `old.` stands a field of the old version.

```diff
  contract B {
    entity Member(who: address) { points: UInt }
    state boss: address constructor() { boss = caller } upgradeable by boss
  }
  contract A {
    entity Member(who: address) { points: UInt }
    upgrade from B {
-     Member.points = old.Member.score
+     Member.points = old.Member.points
    }
  }
```

### `Member.points has another type in B than Member.points has here`

The words stay where they are, so their type stays too.

```diff
  contract B {
    entity Member(who: address) { points: UInt }
    state boss: address constructor() { boss = caller } upgradeable by boss
  }
  contract A {
-   entity Member(who: address) { points: uint128 }
+   entity Member(who: address) { points: UInt }
    upgrade from B { Member.points = old.Member.points }
  }
```

### `Coin has to begin with the members it has in B`

The members are stored as numbers. New ones come at the end.

```diff
  contract B {
    enum Coin { DAI, USDC }
    state held: UInt[Coin]
    state boss: address constructor() { boss = caller } upgradeable by boss
  }
  contract A {
-   enum Coin { USDC, DAI, LUSD }
+   enum Coin { DAI, USDC, LUSD }
    state held: UInt[Coin]
    upgrade from B { held = 0 }
  }
```

### `g is not a view of both versions`

Behind `except` stand views of both versions whose answers may differ.

```diff
  contract B {
    state x: UInt
    external view f() = x
    state boss: address constructor() { boss = caller } upgradeable by boss
  }
  contract A {
    state x: UInt
    external view f() = 2 * x
-   upgrade from B except (g) { x = old.x }
+   upgrade from B except (f) { x = old.x }
  }
```

### `upgradeTo(address) is the method that upgrades B`

While both versions exist, this method belongs to the old one. The new version cannot use its name for something else.

```diff
  contract B { state x: UInt state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: UInt
    upgrade from B { x = old.x }
-   external upgradeTo(next: address) { x = 1 }
+   external restart() { x = 1 }
  }
```

### `this line changes x twice on one way through f. All changes happen together at the end, so an assignment excludes any other change`

The body of `each` runs once for each member, and the field would be set each time.

```diff
  contract A {
    enum Coin { DAI, USDC }
    state x: UInt
    external f(n: uint128) {
-     each c in Coin { x = n }
+     x = n
    }
  }
```

### `this line reads x, but line 5 has already changed x. All changes happen together at the end, so this would be the old value. Read it before that change, or name the new value, as in let after = x + n`

The line looks as if it read the new value. Here the event should get the new one, so it gets a name:

```diff
  contract A {
    state x: UInt
    event Now(UInt)
    external f(n: uint128) {
-     x += n
-     emit Now(x)
+     let after = x + n
+     x = after
+     emit Now(after)
    }
  }
```

If you want the old value, move the line up. If more than one line needs it, write `let before = x` first. In a table the entry can be the same one unless the keys are two different constants.

### `the return of f reads x, but line 4 has already changed x. All changes happen together at the end, so this would be the old value. Read it before that change, or name the new value, as in let after = x + n`

The same for the value of a `return`, which always stands behind the changes.

```diff
  contract A {
    state x: UInt
    external f() {
-     x += 1
-     return x
+     let id = x
+     x += 1
+     return id
    }
  }
```

### `this line reads x, but it has already changed x. All changes happen together at the end, so this would be the old value. Read it before that change, or name the new value, as in let after = x + n`

The change and the reading stand in one line, or in a block of `each`, which runs once for every member.

```diff
  contract A {
    state x: UInt
-   external f(n: UInt) { x = n require x < 10 }
+   external f(n: UInt) { x = n require n < 10 }
  }
```

### `f changes x twice on one way, here and in line 5. All changes happen together at the end, so an assignment excludes any other change`

A method does not run line by line. Say in one line what the field is at the end.

```diff
  contract A {
    state x: UInt

    external f(n: uint128) {
      x = n
-     x += 1
    }
  }
```

## Properties

### `expected a property`

The file for `hence prove` has an `import` and at least one `property`.

```diff
@@ B.hence @@
  contract B {
    state x: uint256
    external f(n: UInt) { x += n }
  }
@@ A.hence @@
  import "B.hence"
+ property Grows of B { nondecreasing(x) }
- // property
```

### `unknown contract C`

Behind `of` stands a contract of an imported file.

```diff
@@ B.hence @@
  contract B {
    state x: uint256
    external f(n: UInt) { x += n }
  }
@@ A.hence @@
  import "B.hence"
- property Grows of C { nondecreasing(x) }
+ property Grows of B { nondecreasing(x) }
```

### `Grows is empty`

A property has at least one condition.

```diff
@@ B.hence @@
  contract B {
    state x: uint256
    external f(n: UInt) { x += n }
  }
@@ A.hence @@
  import "B.hence"
- property Grows of B { }
+ property Grows of B { nondecreasing(x) }
```

### `property Grows is declared twice`

Two properties have the same name.

```diff
@@ B.hence @@
  contract B {
    state x: uint256
    external f(n: UInt) { x += n }
  }
@@ A.hence @@
  import "B.hence"
  property Grows of B { nondecreasing(x) }
- property Grows of B { x < 2^256 }
+ property Fits of B { x < 2^256 }
```

### `only nondecreasing has exceptions`

`except` names methods that may lower a value. A condition without `nondecreasing` has to hold after every method.

```diff
@@ B.hence @@
  contract B {
    state x: uint256
    external f(n: UInt) { x += n }
    external reset() { x = 0 }
  }
@@ A.hence @@
  import "B.hence"
- property Small of B { x < 2^256 except (reset) }
+ property Small of B { x < 2^256 }
```

### `B has no method clear`

Behind `except` stand methods of the contract.

```diff
@@ B.hence @@
  contract B {
    state x: uint256
    external f(n: UInt) { x += n }
    external reset() { x = 0 }
  }
@@ A.hence @@
  import "B.hence"
- property Grows of B { nondecreasing(x) except (clear) }
+ property Grows of B { nondecreasing(x) except (reset) }
```

### `g is a view and changes nothing`

A view cannot lower anything, so it is no exception.

```diff
@@ B.hence @@
  contract B {
    state x: uint256
    external f(n: UInt) { x += n }
    external view g() = x
  }
@@ A.hence @@
  import "B.hence"
- property Grows of B { nondecreasing(x) except (g) }
+ property Grows of B { nondecreasing(x) }
```

## The compiler

### `total can need more than one word, for example after add(2), then add(2^256-1)`

A `UInt` has no upper limit, but a word of the storage has one. The report shows calls that go beyond it. With the type `uint256` a change above the limit reverts. If the protocol has a limit of its own, declare it as an invariant and require it where the field grows, as in the next message. See [`uint256` or `UInt`](reference/state.md#fields).

The total of a `sum` needs no slot and no limit if only the rule reads it. If something else does, the message names the line: `Without a slot it could have any size, but in line 8 all() needs its value`. If the compiler finds no such calls, the open proof names it in the same way: `line 8: all() needs the value of total, so total has a slot`.

```diff
  contract A {
-   state total: UInt
+   state total: uint256
    external add(n: UInt) { total += n }
  }
```

### `` a call can break the invariant `count <= 100` in line 3, for example add(101). Write a `require` for it where count changes ``

The invariant limits a field, and the method does not keep the limit. The code never adds a check by itself, since the call would then fail for a reason that is not in the source.

```diff
  contract A {
    state count: UInt
    invariant count <= 100
    external add(n: UInt) {
+     require count + n <= 100 else "full"
      count += n
    }
  }
```

### `a constructor does not support a call of another contract yet. Write it into a method that works only once`

While a contract is created, it cannot call others.

```diff
  interface Feed { view price(): UInt }
  contract A {
    endpoint Source using Feed
    state feed: Source
    state x: UInt
+   state started: bool
-   constructor(s: Source) { feed = s x = call s.price() }
+   constructor(s: Source) { feed = s }
+   external start() {
+     require !started
+     started = true
+     x = call feed.price()
+   }
  }
```

### `a constructor does not support a payment of ether yet. Write it into a method that works only once`

While a contract is created, it can take ether and not send any.

```diff
  contract A {
    state started: bool
-   constructor(to: address) payable { send(to, paid) }
+   constructor() payable { }
+   external start(to: address) {
+     require !started
+     started = true
+     send(to, self.balance)
+   }
  }
```

### `a constructor does not support the creation of another contract yet. Create B in a method`

While a contract is created, it cannot create others.

```diff
  contract B { state y: UInt }
  contract A {
    state child: address
-   constructor() { child = create B() }
+   external start() {
+     require child == zero
+     child = create B()
+   }
  }
```

### `a constructor does not support a search for a root yet, except for that of a constant. Take the root as an argument and require that it is the right one`

Checking a root costs less than finding it, and the caller can compute it.

```diff
  contract A {
    state x: UInt
-   constructor(n: uint128) {
-     let r = max ? { r * r <= n }
+   constructor(n: uint128, r: uint128) {
+     require r * r <= n && n < (r + 1) * (r + 1)
      x = r
    }
  }
```

### `strings in a call are not supported`

A text can be stored, taken and returned by the methods of the contract itself, but it cannot be a part of a call, an event or an error.

```diff
  interface Names { view name(): String[32] }
  contract A {
    endpoint Source using Names
    state x: UInt
    external f(s: Source) {
-     let n = call s.name()
-     require n == "A"
      x = 1
    }
  }
```

### `no solver for this choice: no greatest solution; the test is monotone in the wrong direction`

The condition holds for every large number, so there is no greatest one.

```diff
  contract A {
    external f(n: uint128) {
-     let m = max ? { m >= n }
+     let m = min ? { m >= n }
      return m
    }
  }
```

### `no solver for this choice: mod of the unknown; the test is not monotone`

The compiler finds a number by a formula or by halving an interval. This condition changes between true and false, so neither works.

```diff
  contract A {
    external f(n: uint128) {
+     require n < 7
-     let m = min ? { m % 7 == n }
+     let m = n
      return m
    }
  }
```

### `no solver for this choice: pow of the unknown; only linear equations have a unique solution here`

Without `min` or `max` the unknown has to follow from an equation in which it occurs once, without a power.

```diff
  contract A {
    external f(n: uint128) {
-     let m = ? { 2^m == n }
+     let m = min ? { 2^m >= n }
+     require 2^m == n
      return m
    }
  }
```

### `no solver for this choice: the unknown grows alike on both sides; the test is not monotone`

The unknown has a square or a higher power on both sides.

```diff
  contract A {
    external f(n: uint128) {
-     let m = max ? { m * m * m <= m * m + n }
+     let m = max ? { m * m * m <= n }
      return m
    }
  }
```

### `no solver for this choice: zero may violate the constraint; the test is not monotone`

A search for the greatest number begins at 0. Here 0 does not satisfy the condition.

```diff
  contract A {
    external f(n: uint128, k: uint128) {
+     require n > k
-     let m = max ? { m * k + 5 <= m * n }
+     let m = min ? { m * k + 5 <= m * n }
      return m
    }
  }
```

### `whether the condition has a value depends on the unknown`

A difference or a quotient inside of the condition has no value for some numbers. Write the condition without them.

```diff
  contract A {
    external f(n: uint128, k: uint128) {
-     let m = max ? { if m > 3 then k - m >= 2 else m <= n }
+     let m = max ? { m <= n && m + 2 <= k }
      return m
    }
  }
```

### `the solution has no bound below 2^512`

The code computes roots of numbers with at most eight words, and this root itself can need more than two.

```diff
  contract A {
    external f(n: uint128) {
-     let m = max ? { m^2 <= n^9 * n^9 }
+     let m = n^9
      return m
    }
  }
```

### `a value needs 9 words`

The code computes with at most eight words, that is 2048 bits.

```diff
  contract A {
    external f(n: uint256) {
-     require n^9 > 5
+     require n > 1
    }
  }
```

### `division by a value of 3 words`

The code divides by numbers of at most two words. State a limit for the divisor above this line, if the factors have none.

```diff
  contract A {
-   external f(a: uint256, b: uint256, c: uint256) = a * b * c / (c * c * c + 1)
+   external f(a: uint256, b: uint256, c: uint256) = a * b / (c * c + 1)
  }
```

### `an unknown value inside a branch`

`= ?` stands once below the branches. The branches change the other fields.

```diff
  contract A {
    state x, y: uint256
    invariant x == 2 * y
    external f(n: UInt) {
-     if n > 3 {
-       y = n
-       x = ?
-     }
+     y = if n > 3 then n else y
+     x = ?
    }
  }
```

### `two unknown values in one sum`

One equation determines one number.

```diff
  contract A {
    state supply: uint256
    entity Holder(who: address) { amount: uint256 }
    invariant sum(Holder.amount) == supply
    external f(a: Holder, b: Holder, n: uint256) {
      require a != b
      supply += n
-     a.amount = ?
+     a.amount += n / 2
      b.amount = ?
    }
  }
```

### `a rule relates the unknown value to every place`

The rule says something about every record, and the code would have to go through all of them.

```diff
  contract A {
    state most: uint256
    entity Holder(who: address) { amount: uint256 }
    invariant each h: Holder, h.amount <= most
    external f(n: uint256) {
      Holder(caller).amount = n
-     most = ?
+     most = if n > most then n else most
    }
  }
```

### `a rule limits a balancing value that other updates may change`

The difference that goes to one record would have to be checked against another change of the same record. If both are the same record, that check is missing.

```diff
  contract A {
    state supply, cap: uint256
    entity Holder(who: address) { amount: uint256 }
    invariant sum(Holder.amount) == supply
    invariant each h: Holder, h.amount <= cap
    external f(a: Holder, n: uint256) {
+     require a != Holder(caller)
      supply += n + 1
      a.amount += 1
      Holder(caller).amount = ?
    }
  }
```

### `the balancing amount may be negative at a place with other updates`

The same record gets a value and pays the difference. Say that the two are not the same.

```diff
  contract A {
    state supply: uint256
    entity Holder(who: address) { amount: uint256 }
    invariant sum(Holder.amount) == supply
    external f(a: Holder, n: uint256) {
+     require a != Holder(caller)
      supply = n
      a.amount = 1
      Holder(caller).amount = ?
    }
  }
```

### `an unknown value at a place with other updates`

Two lines can mean the same record, and one of them says what it is. Say that they are not the same, or let the invariant determine both.

```diff
  contract A {
    entity Holder(who: address) { amount: uint256 double: uint256 }
    invariant each h: Holder, h.double == 2 * h.amount
    external f(a: Holder, b: Holder, n: uint256) {
+     require a != b
      a.amount = n
-     b.double = 4
+     b.amount = 2
+     b.double = ?
      a.double = ?
    }
  }
```

### `the invariants do not determine an unknown value step by step`

The equations have to give the unknown values one after another. Here only their product is known.

```diff
  contract A {
    state x, y, area: uint256
    invariant x * y == area
    external f(n: uint128, w: uint128) {
      area = n * w
-     x = ?
+     x = w
-     y = ?
+     y = n
    }
  }
```

### `mod in an invariant about an unknown value`

An invariant with a remainder does not determine a number. Write the field that follows from the other one.

```diff
  contract A {
    state x, y: uint256
    invariant x % 5 == y
    external f(n: uint256) {
-     y = n
-     x = ?
+     x = n
+     y = n % 5
    }
  }
```

### `` a call can break the invariant `y <= 5`… ``

The invariant does not mention the unknown field, so it does not limit it, and the code has no reason to check it. The report shows a call that breaks it. State the condition in the method.

```diff
  contract A {
    state x, y, z: uint256
    invariant z == x
    invariant y <= 5
    external f(n: uint256) {
+     require n <= 5
      x = n
      y = n
      z = ?
    }
  }
```

### `name holds texts of up to 1000 bytes, and a text in the storage can have at most 992`

A text in the storage has at most 992 characters.

```diff
  contract A {
-   state name: String[1000]
+   state name: String[992]
-   external f(s: String[1000]) { name = s }
+   external f(s: String[992]) { name = s }
  }
```

### `selector clash: f130736() and f8491()`

The first four bytes of the hash of both signatures are the same, so a call could mean either. Rename one of them.

```diff
  contract A {
    state x: uint256
    external f8491() { x = 1 }
-   external f130736() { x = 2 }
+   external g130736() { x = 2 }
  }
```

### `upgrades are not supported yet for a contract that calls others or needs a loop`

The certificate about two versions covers no calls, no roots and no creations yet.

```diff
  contract A {
    state boss: address
    state x: uint256
    constructor() { boss = caller }
    upgradeable by boss
    external f(n: uint256) {
-     let m = max ? { m^3 <= n }
-     x = m
+     x = n
    }
  }
```

### `a second version that can be upgraded again is not supported yet, so there are at most two versions`

The new version is the last one. Leave `upgradeable by` out.

```diff
  contract B { state x: uint256 state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: uint256
-   state boss: address
    upgrade from B {
      x = old.x
-     boss = old.boss
    }
-   upgradeable by boss
  }
```

### `A replaces B, so its package is needed. Add --callee SOURCE PACKAGE with the source and the package of B`

The compiler takes the places of the fields from the package of the old version. Build that one first and name it in the command.

```diff
  contract B { state x: uint256 state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: uint256
    upgrade from B { x = old.x }
  }
```

### `upgrades do not support strings in the storage yet, such as name`

Neither version can store a text.

```diff
  contract B { state x: uint256 state boss: address constructor() { boss = caller } upgradeable by boss }
  contract A {
    state x: uint256
-   state name: String[32]
    upgrade from B {
      x = old.x
-     name = "abc"
    }
+   external view name() = "abc"
  }
```

### `upgrades do not support dropping Member.score yet while other fields of the same entries stay`

The fields of a record share its place. Keep the field and stop using it.

```diff
  contract B {
    entity Member(who: address) { points: uint256 score: uint256 }
    state boss: address
    constructor() { boss = caller }
    upgradeable by boss
  }
  contract A {
-   entity Member(who: address) { points: uint256 }
+   entity Member(who: address) { points: uint256 score: uint256 }
    upgrade from B {
      Member.points = old.Member.points
+     Member.score = old.Member.score
    }
  }
```

### The parts of "no solver for this choice"

The message has two halves. The first one says why no formula gives the number, and the second one why halving an interval does not find it. [What the compiler can find](reference/unknowns.md#what-the-compiler-can-find) has the rule behind both.

| Message | Cause and repair |
| --- | --- |
| `… of the unknown` | The word is the operation in which the unknown stands: `mod` is `%`, `pow` a power, `div` a quotient, `ite` an `if` and `eq` a comparison with `==`. Write the condition without it |
| `no greatest solution` | Every large number satisfies the condition. Use `min ?`, or turn the comparison round |
| `zero may violate the constraint` | A search for the greatest number begins at 0, and 0 has to satisfy the condition |
| `both sides have degree two or more` | A square of the unknown stands on both sides. Bring them to one side |
| `the unknown grows alike on both sides` | The highest powers of both sides are the same or too similar. Bring them to one side |
| `the constraints differ between cases` | The branches of an `if` have different numbers of conditions. Give them the same form, or choose two numbers and then one of them |
| `an interval of solutions that may exclude zero` | One condition limits the number from below and another one from above. Leave the upper limit out of the search and state it with `require` behind it |
| `only linear equations have a unique solution here` | `let x = ? { … }` needs an equation in which the unknown occurs once. Use `min ?` or `max ?` and a `require` |
| `the test is not monotone` | The condition can become true, false and true again while the number grows |
| `the test is monotone in the wrong direction` | For `max ?` the condition has to hold up to some number, and for `min ?` from some number on |
| `the constraints point in different directions` | One condition holds for small numbers and another one for large ones. Choose the number with one of them, and state the other one with `require` |

### More limits of the compiler

These messages come from large or unusual sources, so they have no small one here.

| Message | Cause and repair |
| --- | --- |
| `cannot schedule the stack` | The method needs too many values at the same time. Compute some of them later, or move a part into a transition |
| `the shortest runtime has … bytes, but at most … can be deployed` | The contract is too large for the EVM. Build it with `--library`, or divide it into two contracts |
| `… has no shared mathematics that a library could hold` | The contract has no calculation that `--library` could take out. Build it without this option |
| `a record of … needs … words, and it can have at most …` | A record has at most 32 words. Put some of the fields into a second entity with the same key |
| `the solution has no bound below a word` | The chosen number can be larger than 2^256. State limits for the numbers in the condition with `require` above it |
| `upgrades do not support … yet: in this storage the first key of every table is an address or shorter, and … is longer` | The tables of the old version all begin with an address or a small key. Give the new one such a key too |
| `the compiler itself fails` | This is a mistake in Hence and not in your source. [Report it](troubleshooting.md#report-a-problem) with the source |
| `internal error, the specification is not well formed` | The same |
| `the length of the creation code does not settle` | The same |
| `cyclic SSA substitution at …` | The optimizer traced a temporary value back to itself and stopped. [Report the compiler error](troubleshooting.md#report-a-problem) with the source and build options |

## The report of a proof

The source is accepted, and the proof about the bytecode has an open condition. That does not show that the contract is wrong. [Troubleshooting](troubleshooting.md#a-condition-of-the-proof-is-open) explains how to read the lines, and which forms this version does not prove yet.

| Message | Cause and repair |
| --- | --- |
| `The call can break` | The report shows a call and the numbers before and after it. Try them by hand. If they are possible, the method or the invariant is wrong |
| `It is not proved that the call keeps` | No call that breaks the invariant was found, and no proof. The invariant can be false or too hard for the proof. State it as a [property](checking/properties.md) to find out |
| `The call can leave less ether than it owes` | The report shows a call after which the contract has less ether than the [invariant about `self.balance`](reference/invariants.md#the-ether-that-the-contract-owes) says. Most often a line is missing that lowers what is owed where `send` pays |
| `It is not proved that the ether of the contract covers what it owes` | The same without numbers that show it. The invariant can be false or too hard for the proof |
| `The invariants allow more than one value for …, such as … and …` | `= ?` stands for the only value. Write `= min ?` or `= max ?`, or add an equation |
| `It is not proved that the invariants allow only one value for …` | If an equation determines the value, the source can be right. Otherwise add one |
| `the new value of … has to fit one word of the storage` | Nothing limits the field. Declare it as `uint256`, or state a limit as an invariant and require it where the field grows |
| `it is not proved that the code finds the number` | The proof about a chosen number is missing. Shorter conditions help, see [forms that verify](troubleshooting.md#a-correct-contract-is-refused) |
| `it is not proved that the specification does so too` | On one way the code reverts or answers, and the proof does not see that the source says the same. Most often a limit is missing that you have in mind. Write it as a `require` or an invariant |
| `the search ran out of its budget` | The calculation is too long for the proof. Divide the method, or limit its numbers. If it uses the time of the block, `--clock 64` helps |
| `there are … ways through the branches in …, and the engine proves each of them on its own` | Every `if` doubles the ways. Write a branch that only chooses a number as `if … then … else` |
| `the … entries of … that … writes can coincide in … ways` | Two keys can be the same or not, and each case has a proof of its own. Say with `require` which keys differ, or change fewer records in one call |
| `there are more than … paths through it` | The same as for the ways through branches |
| `no creation of … that succeeds was found` | The search tried some arguments. Give one that works with `--example`. If there is none, the constructor contradicts an invariant |
| `… writes an entry, and nothing in the text of the source keeps its key within the type of the key` | Give the parameter the type of the key |
| `the constructor of … reads the block time or makes a call, which a contract that another one creates cannot do yet` | Set the time in a method, or create the contract from outside |
| `a path takes more than … steps or too much work. A loop is followed round by round here, and it may have no end` | The constructor computes a root. Take it as an argument and require that it is the right one |
| `… takes no ether any more` | This is no refusal. The report of an upgrade lists what callers of the old version lose. Declare the method `payable` if they rely on it |
| `… is not a view any more` | This is no refusal either. A contract that calls the method inside of a view fails after the upgrade |

## The report of a theorem

`hence theorem` prints these lines below the name of a [theorem](checking/theorems.md#read-the-result).

| Message | Cause and repair |
| --- | --- |
| `ONLY IF` | The proof is right, but the theorem can say less than it seems to. Behind it stands a [condition](checking/theorems.md#conditions) that you have to check yourself |
| `could not show that this call keeps the statement` | The induction over the calls stops at the method in front of these words. If the report shows a history, the statement is false. Without one it is open, and often an invariant is missing |
| `no search for a counterexample: …` | Nothing has looked for calls that break the statement. The rest of the line says why |

These messages end the command:

| Message | Cause and repair |
| --- | --- |
| `no such file or folder: …` | The path is relative to the folder in which you run the command |
| `another run still checks …` | Only one run at a time can check a project. Wait until the other one has ended |
| `--jobs is a positive number` | How many files are compiled, and how many searches run, at the same time |
| `--search is a number of seconds, or 0` | How long the search for a counterexample may take. With 0 there is none |
| `--minutes is a positive number` | How long the whole command may take. The report says what was not done by then |
| `--accept …: there is no theorem of this name` | Give the name as the report shows it |
| `it is a package of …, and no theorem speaks about …` | Leave out the package, or import its contract with `hence_import` |
| `the package was built from … of … than the one that the theorems import` | The source has changed since. Import the source of the package, or build again |
| `the code of … can be replaced. A theorem cannot be stated yet for the package of such a contract` | Leave out `--package`. The theorem is then checked for the source |
| `Lean ended with exit code …` | Lean stopped without a result, and nothing is decided about the theorems. If there was enough memory, [report it](troubleshooting.md#report-a-problem) |
| `the compiled theorems could not be checked: …` | The theorems do not count as proved. The rest of the line says why |

## Files and packages

| Message | Cause and repair |
| --- | --- |
| `no such file: …` | The path of a source is relative to the folder in which you run the command |
| `… is a folder, and the source is one file` | The first argument is a source, and the second one a package |
| `no such package: …` | `build` makes a package, and `verify` checks one that exists |
| `… is a file, and a package is a folder` | The first argument is a source, and the second one a package |
| `… exists, and a build never overwrites anything. Choose a new folder, for example …` | A package is evidence, so the old one stays. Take the folder that the message names, or remove the old one yourself |
| `examples exists here, and it stays as it is. Run the command in another folder for fresh ones` | `hence examples` never overwrites your copy, since you could have changed it |
| `… exists now, although it did not when this build began. It stays as it is` | Another build was faster. Choose a new path |
| `the package was built from a different source` | Even a space counts. Verify with the `source.hence` of the package, or build again |
| `the package lacks …` | A file is missing. Copy the whole folder |
| `… is not a hexadecimal image` | The file was changed after the build |
| `the hints belong to a different …` | Files of two packages are mixed |
| `hints.json does not describe a package: …` | The file was changed, or another version of Hence wrote it. Build again |
| `the loop at pc … of … has no annotation` | The same |
| `field ….… overlaps another field` | Two fields claim the same bits of a storage word. Check their offsets, shifts and widths in the proposed layout |
| `invalid row dimensions for …` | A rectangular table needs at least two bounded keys. Its stride must equal two raised to the sum of the key widths |
| `wrong row widths for …` | The widths recorded in the old package disagree with its source. Supply the original source and matching package for the upgrade |
| `expected one kind of layout entry at …` | Choose one of `scalar`, `direct`, `hashed` and `steps` for this entry in `hints.json` |
| `expected a list of steps in entry …` | Put the steps in an array, even when there is only one |
| `expected one operation per step in entry …` | Use one of `map`, `row`, `field`, `list` and `hash` per step |
| `expected a mapping order in entry …` | Set `map` to the string `key-slot` or `slot-key` |
| `` … hashes the key before its slot, as Solidity does, and … the slot before its key, as Vyper does. One contract can have only one of the two orders here. Correct `map` of the wrong one in the layout of hints.json `` | Only hints from another tool than `hence build` can say this. A compiler uses one order for the whole contract, so one of the two is wrong. Code that really has both, which inline assembly can do, cannot be proved yet |
| `the mapping of … has the order …. There are key-slot, as in Solidity, and slot-key, as in Vyper` | The same: correct `map` in the layout of `hints.json` |
| `a named input has words, a text or bytes: …` | `named` in the layout of `hints.json` lists the inputs whose keccak the code holds as a constant, each as `{"words": [...]}`, `{"text": "..."}` or `{"bytes": "0x..."}`. `hence import` writes them so; correct the entry |
| `a named input has a word of more than 32 bytes: …` | The same: each of its `words` is a number below 2^256 |
| `the creation code does not install runtime.hex` | The two files belong to different builds |
| `abi.json is not the interface of the source` | The file was changed after the build |
| `the code is shorter than its prologue` | `runtime.hex` was changed after the build |
| `this package was made by Hence 0.1.0-alpha.3 or an older version. Build it again from its source` | The form of the packages has changed since |
| `the theorem is about a different package` | The certificate has other hashes than the files. This is a fault of Hence, so [report it](troubleshooting.md#report-a-problem) |
| `the theorem has other fields in the code than the package` | The same for the [fields that stand in the code](cli.md#fields-in-the-code) |

### Several contracts

| Message | Cause and repair |
| --- | --- |
| `…, so its package is needed. Add … of …` | The contract calls, creates or replaces another one. Build that one first, and name its source and its package behind the option that the message shows |
| `the package given for … was built from another … than the one in the source of …` | Two different contracts have the same name. Build the package from the source that this one imports |
| `two packages are named …` | Give each contract one `--callee` |
| `the package of … in created was built from a different source` | The folder `created` was changed after the build |
| `… asks a library, so its package is needed in …/library` | Copy the package with its folder `library` |
| `the library of …: …` | The package of the library was refused. The rest of the line says why |
| `… replaces another version, and only the contract itself can do that` | A contract that this one calls cannot be a new version of another one yet |
| `… belongs to a family of two, itself and the version … that it replaces` | A new version takes one `--callee`, the old version |
| `a version that replaces another one cannot call other contracts or have loops yet` | Leave out the call or the root in the new version |
| `a version that replaces another one cannot use a library yet` | Build it without `--library` |

### Code that exists already

These words and files are for [contracts that somebody else has compiled](existing-code.md).

| Message | Cause and repair |
| --- | --- |
| `expected short or wide` | `decodes` says how the code reads its input: `decodes short`, `decodes wide` or both. `hence import` finds the right words in the bytes |
| `short twice` | Write the word once |
| `wide twice` | Write the word once. `wide` covers `wide answers` already |
| `second line about decoding` | One line `decodes …` has all the words |
| `` `decodes` describes code that exists already. The compiler always checks the length and the types of calldata `` | Remove the line. A contract that Hence compiles does not need it |
| `` `else invalid` describes code that exists already. The compiler never writes INVALID `` | Give the condition another reason, or none |
| `` `its reason` stands only behind a call. Write `let ok = call …(…) else its reason`, then `require ok` `` | It passes on the data with which the other contract has refused, so there has to be a call. A `require` has a text or an error of its own |
| `the reason behind this call cannot be compiled yet` | `verify` can prove it for code that exists. For a contract that Hence compiles, leave the reason out |
| `a package of a proxy has …, and its hints describe this code` | Either the file `implementation.hex` or its description in `hints.json` is missing. Link the package again with `--proxy` |
| `the hints belong to a different implementation` | `implementation.hex` was changed after the package was linked |
| `` a version with `upgradeable by` or `upgrade from` has its own way to other code, and no proxy in front of it `` | Describe the code behind the proxy without these words |
| `a contract with upgrades or behind a proxy is always checked as a whole` | Leave out `--only`, `--part` and `--since` |
| `the theorem has another proxy than the package` | The certificate and the files differ. This is a fault of Hence, so [report it](troubleshooting.md#report-a-problem) |
| `the theorem has other fields in the code than the package` | The same |

## Options

[Commands](cli.md) has all options. Those that leave out a part of the proof, `--only`, `--part` and `--since`, are for work on the engine and exist only in `scripts/core.py` of a checkout.

| Message | Cause and repair |
| --- | --- |
| `… is not a natural number` | An argument of `--example` is a number without a sign, in decimal digits or with `0x` |
| `the example has a number that is too large for its place` | An argument of `--example` does not fit its type |
| `--library is for build, the package keeps it` | `verify` reads the address from the package |
| `--example is for build, the package keeps it` | `verify` reads the example from the package |
| `--apart is for build, the package keeps it` | The places of the fields are in `hints.json`, and `verify` reads them there |
| `--no-estimates is for build, the package keeps it` | The package already contains the selected root search. Omit this flag from `verify`. |
| `--runs is a positive number for build` | How many calls you expect. A small number gives short code, and a large one cheap calls |
| `--jobs is a number from 1 to 64` | How many paths of a method are proved at the same time |
| `--memory is a number of gigabytes from 3 on` | The engine alone takes 2 |
| `--clock is a number of bits from 32 on` | `--clock 64` assumes block times below 2^64 seconds |
| `--block-gas-limit is a number from 21000` | The least that a transaction costs |
| `--only and --part exclude each other` | `--only` leaves out all methods except one, and `--part 1/3` all paths except a third |
| `--since is for verify, a new package has no earlier version` | Leave it out |
| `--since needs a package of the same source, use --only for another one` | `--since` leaves out the paths that are the same in both packages |
| `--since needs a package with the same hints, but these differ: …` | Verify the whole package |
| `--clock belongs to a --package` | A property of a source holds for every time |

## Properties and packages

| Message | Cause and repair |
| --- | --- |
| `source.hence in the package cannot be read: …` | The package lacks its source, or an older version of Hence wrote it. Build again |
| `the property … is about …, and this is a package of …` | Give the package of the contract that the property names |
| `the package was built from … that the file imports` | The source has changed since. Import the source of the package, or build again |
| `A property cannot be proved yet for the package of such a contract` | Leave out `--package`. The property is then proved for the source |
| `it is not a package of the contract that the properties are about` | Give the package of the contract that the property names |

## The installation

| Message | Cause and repair |
| --- | --- |
| `Install Elan (https://lean-lang.org/install/) and add lake to PATH.` | The command needs Lean, which Elan installs |
| `compiling the engine. This happens once and takes several minutes` | Wait. Each version of Hence does this at its first use. It took about 3 minutes here with 16 threads, and 6 with four |
| `the engine does not compile` | The rest of the message is from Lean. Update the checkout and install the version of Lean that `lean-toolchain` names |
| `compile the engine first: lake build …` | Only in a checkout. Run the command that the message names |
| `the Python of the engine cannot be used` | `HENCE_SOLVER_PYTHON` names a Python that does not start. Unset it, or name another one |
| `the engine needs Z3 and cvc5 in the versions of …` | Only in a checkout, since the installed command brings both. Run the commands that the message names |
| `the certificate failed for no stated reason` | Lean ended without a result. Nothing is decided about the contract. This is a fault of Hence |
| `the proof failed for no stated reason` | The same for a property |
| `Lean reached its limit of … GB of memory` | What Lean had not finished is undecided. Give it more with `--memory GB` |
| `Lean was killed from outside, most likely because the memory ran out` | Try again on a machine with more memory, or with fewer `--jobs` |
| `The engine in … is damaged` | A file in the cache has changed. Remove the folder that the message names, and the next command unpacks and compiles it anew |
| `The engine cannot be unpacked in …` | Most often the disk is full, or the folder cannot be written |
| `Use a private XDG_CACHE_HOME. Unsafe cache directory` | Other users can write into the cache and could change the engine. Name a folder that belongs to you alone |
| `Corrupt engine archive. Reinstall the Hence package.` | The download was not complete. Install the package again |
| `The command ended without an answer` | The program was ended or damaged, so nothing is decided. Run it again |
