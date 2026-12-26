# Source files

A source is a text file in UTF-8. Its name ends with `.hence`.

```hence verified file=Counter.hence
// Anybody can count.
contract Counter {
  state total: uint256

  external add(n: UInt) {
    total += n
  }
}
```

## The grammar

[hence.ebnf](hence.ebnf) is the whole grammar of the language, in the notation that the specification of Go uses. A test compares it with the parser in both directions, on all sources of the repository and on thousands of random texts. The other pages quote it where the form of a construct needs it.

A rule gives a name to a form. Quotes surround what stands in the source, `[ ]` can be left out, `{ }` can be repeated or left out, and `|` separates choices:

```ebnf
Import      = "import" string .
Contract    = "contract" name [ "extends" name ] "{" { Declaration } "}" .
Transition  = "transition" TransitionName Parameters Block .
Block       = "{" { Statement } "}" .
```

The grammar says which texts can be read. Whether a name is known and a type fits is described on the page of each construct.

Meaning: none of its own. [`Surface.read`](../../Hence/Core/Spec/Parse.lean) turns a text into a tree, and [`Resolve.contract`](../../Hence/Core/Spec/Source.lean) turns the tree into a specification.

## Lines, spaces and comments

Line breaks and spaces separate words and have no other meaning. A statement needs no mark at its end, and the order of operators does not depend on spaces.

So the next line can continue a statement that looks complete. A `(` after a name and a `[` after a value always belong to what stands before them.

A comment starts with `//` and ends with the line. There are no comments over several lines. A comment can hold every letter of every language, but no character that could hide where it ends, such as the ones that change the direction of writing:

```text
line 3: a comment contains the character 8238, which can hide where it ends
```

Outside of comments, a source holds only ASCII.

Meaning: none, the reader drops them. See [`Surface.tokens`](../../Hence/Core/Spec/Parse.lean).

## Names

A name consists of the letters `A` to `Z` and `a` to `z`, digits and `_`, and does not begin with a digit. Capital and small letters are different. [Some words](index.md#words) cannot be names.

```ebnf
letter      = "A" … "Z" | "a" … "z" | "_" .
digit       = "0" … "9" .
name        = letter { letter | digit } - reserved .
```

**Declarations.** A field, a constant, an `enum`, its members, an `entity`, a `relation`, an `endpoint`, a `function`, a `curve` and a `transition` share one space of names, and each needs a name of its own:

```hence refused
contract Twice {
  state total: uint256
  const total = 3
}
```

```text
line 3: name total is declared twice
```

So two enumerations cannot have a member of the same name. These have a space of their own each:

* the methods, the events, the errors and the interfaces. A method can have the name of a field, as in `external total() = total`,
* the fields of each `entity`. `Lender(a).amount` and `Borrower(a).amount` are two fields, and `amount` can be a field of the contract too.

**Names inside of a method.** A parameter, a `let` and the name behind `each` cannot have the name of a field, a constant, a member of an `enum` or a `relation`. So `total` means the field in the whole contract:

```hence refused
contract Hidden {
  state total: uint256
  external set(total: UInt) { }
}
```

```text
line 3: total is already defined
```

Only the parameters of a [`function`](expressions.md#formulas) may do so, and inside of it they come first.

**How far a name reaches.** A `let` is known from its line to the end of its block. Two branches can use the same name, a block inside of the first one cannot:

<!-- around: contract Reach {
  state x: uint256
HERE
} -->
```hence part
external f(large: bool) {
  if large {
    let step = 100
    x += step
  } else {
    let step = 1
    x += step
  }
}
```

**The order of the declarations** has no meaning, with one exception: a `transition` stands above the methods and transitions that use it.

By custom, types, entities, events and errors begin with a capital letter, and fields, methods and values with a small one.

Meaning: none, a name that you choose is not part of the meaning. In the [ABI](abi.md) the names of methods, events and errors count.

## Numbers and texts

| Form | Value |
| --- | --- |
| `1000000`, `010` | A number in decimal digits. A zero in front changes nothing |
| `10^18`, `90 * 86400` | A number, computed exactly |
| `0xff`, `0x2A` | A number in hexadecimal digits |
| `0x` with 64 hexadecimal digits | A [`bytes32`](types.md#bytes-and-texts), and not a number |
| `0x` with 40 hexadecimal digits | An `address`, and not a number. The checksum in the letters is not checked |
| `0x` with 64 hexadecimal digits | A `bytes32`, such as the hash of a role, and not a number |
| `"too late"` | A text. It holds printable ASCII and no `"` |
| `true`, `false`, `zero` | The two values of `bool`, and the empty address |

```ebnf
number      = digit { digit } | "0x" hex { hex } .
string      = `"` { printable - `"` } `"` .
```

There is no sign, no fraction, no exponent and no `_` between digits:

```hence refused
contract Digits {
  const LIMIT = 1_000_000
}
```

```text
line 2: bad number 1_000_000
```

Write `10^6`. For a part such as 0.3 %, write a quotient: `amount * 3 / 1000`.

Meaning: a number is [`Expr.lit`](../../Hence/Core/Spec/Syntax.lean), however it was written.

## Import

`import "tokens/ERC20.hence"` adds everything that another file declares. The path starts from the folder of the file with the import, and `..` leads one folder up. Imports stand at the top, one in a line. Only comments and empty lines can stand above or between them.

```hence verified
import "Counter.hence"

contract Lucky extends Counter {
  external seven() { total += 7 }
}
```

An import has no meaning beyond the text that it stands for: the files are read as one source, each one behind the files that it imports. A file that is imported several times counts once. Two files cannot import each other.

A package holds the source with all its imports in one file, and `hence verify` reads the files of your source in the same way. Messages name the file and the line where a mistake stands.

A contract that is imported has to be valid itself, unless another one only [extends](state.md#take-over-another-contract) it and adds what it lacks.

Meaning: none, the reader joins the texts. See [`Import.join`](../../Hence/Core/Spec/Import.lean).
