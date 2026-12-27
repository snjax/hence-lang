#!/usr/bin/env python3
"""Sentences of the language reference, each with a source that shows it.

Each row has a sentence of docs/reference/ and a source: the parser accepts it, refuses it with a message, or
the interpreter plays a call with the expected result or data of a revert. A changed sentence is not found any more, so
its row has to be checked again. The examples on the pages have a test of their own, scripts/test_core_docs.py, and the
messages scripts/test_core_messages.py."""
import json, re, subprocess, sys, tempfile
from pathlib import Path

from simulate import Revert, World

ROOT = Path(__file__).resolve().parents[3]
DAY = 86400

# In front of every body below.
OUTSIDE = """interface ERC20 {
  transfer(to: address, amount: UInt): bool
  transferFrom(from: address, to: address, amount: UInt): bool
}
"""
BASE = """endpoint Asset using ERC20 endpoint Other using ERC20 enum Side { buy, sell }
  entity Member(owner: address) { units: uint256 } state asset: Asset state x: UInt state z: UInt[Side]
  event Seen(UInt) error A(UInt) error B() """
WORTH = "transition worth(n: UInt) { let m = max ? { 2 * m <= n } return m } "

# A sentence, a body, and True or a part of the message that refuses it.
READ = [
    *[(text, body, f"{size} sets no limit here. Write UInt, and state the limit in a `require` or an invariant") for text, size, body in (
        *(("can have the type `UInt`, but none with a limit, because nothing would check it there", size, body.replace("uint", size)) for size in ("uint8", "uint128", "uint256") for body in (
            "external f() { let a: uint = 300 }", "function g(n: uint) = n", "transition g(n: uint) { x = n }", "curve root(a: uint) = r { r^2 >= a }")),
        ("The key of a record or a relation is a `UInt` or a `uint256`", "uint8", "entity P(id: uint8) { n: UInt }"),
        ("The key of a record or a relation is a `UInt` or a `uint256`", "uint248", "relation r(address, uint248): UInt"))],
    ("can have the type `UInt`, but none with a limit, because nothing would check it there", "function g(n: UInt) = n curve root(a: UInt) = r { r^2 >= a } transition t(n: UInt) { x = n } external f(n: UInt) { let a: UInt = g(n) t(a) }", True),
    ("The key of a record or a relation is a `UInt` or a `uint256`", "entity P(id: uint256) { n: UInt } relation r(P, uint256): UInt external f(p: P) { r(p, 3) = P(7).n }", True),
    ("Conditions are of the type `bool` and nothing else.", "function g(a: bool) = a external f(n: UInt) { require g(n) }", "argument a of g: expected a condition, found a number"),
    ("a number does not become an address", "function g(a: address) = a external f(n: UInt) = g(n)", "argument a of g: expected address, found a number"),
    ("a number does not become an address", "transition g(a: address) { } external f(n: UInt) { g(n) }", "expected address, found a number"),
    ("Without a type it takes any value.", "function g(a, b) = a == b external f(n: UInt, s: Side) { require g(n, 1) && g(caller, zero) && g(s, buy) && g(true, true) }", True),
    ("A record can be used as its key without conversion", "entity P(id: UInt) { n: UInt } function g(n: UInt) = n + 1 external f(p: P) = g(p)", True),
    ("Line breaks and spaces separate words and have no other meaning.", "entity P(id: UInt) { to: address amount: UInt }", True),
    ("Line breaks and spaces separate words and have no other meaning.", "entity P(id: UInt) { to: address\n amount: UInt }", True),
    ("It has no type: the value says what it is.", "const NOTICE = 10 * 86400 external f() = NOTICE", True),
    ("It has no type: the value says what it is.", "const NOTICE: UInt = 10", "expected ="),
    *[("| `a == b`, `a != b` | Two single values of one type |", body, "a condition compares two values with ==") for body in (
        "invariant x = 1", "invariant each m: Member, m.units = x", "external f(n: UInt) { require x = n x = n }", "external f(n: UInt) { if x = n { x = 1 } }",
        "external f(n: UInt) = if x = n then 1 else 2", "external f(n: UInt) { let m = min ? { 2 * m = n } x = m }")],
    *[("The sum stands alone on one side of `==`.", f"invariant {rule}", 'a sum over records stands in an invariant, alone on one side of ==') for rule in (
        "sum(Member.units) <= x", "x >= sum(Member.units)", "sum(Member.units) + 1 == x", "sum(Member.units) == sum(Member.units)")],
    ("The sum stands alone on one side of `==`.", "invariant x == sum(Member.units)", True),
    ("One field of all records stands in the parentheses", "invariant sum(Member.units + 1) == x", "expected a table or Entity.field inside sum"),
    ("For a limit, limit the total", "state all: uint256 invariant sum(Member.units) == all invariant all <= x external f(n: UInt) { Member(caller).units -= n all = ? }", True),
    ("`invariant each k in Class { c }` is the same for the members of an `enum`.", "invariant each s: Side, z[s] <= x", "Side is an enum, write `each s in Side { … }`"),
    ("`invariant each k in Class { c }` is the same for the members of an `enum`.", "invariant each s in Side { z[s] <= x }", True),
    ("Nothing runs over all accounts or up to a number of the caller", "external f() { each m in Member { x += 1 } }", "Member is an entity. Only an invariant covers all its records, as in `each x: Member, …`"),
    ("A constant uses numbers, texts, addresses, `true`, `false`, members of an `enum` and the constants that are declared above it.",
     "const a = 0x70997970c51812dc3a010c7d01b50e0d17dc79c8 const b = \"text\" const c = true const d = false const e = sell external f(s: Side) { require s == e && c && !d && caller == a }", True),
    ("A constant uses numbers, texts, addresses, `true`, `false`, members of an `enum` and the constants that are declared above it.", "const a = 2^8 - 6 / 2 const b = a * a + 1 external f() = b", True),
    ("the constants that are declared above it", "const a = b const b = 1", "unknown name b"),
    ("Its number can be computed with `+`, `-`, `*`, `/` and `^`, but not with `%`.", "const a = 7 % 3", "a is not constant"),
    ("other formulas, in any order of declaration, but not itself", "function f1(n: UInt) = f2(n) + 1 function f2(n: UInt) = 2 * n external f(n: UInt) = f1(n)", True),
    ("other formulas, in any order of declaration, but not itself", "function f1(n: UInt) = f1(n) external f(n: UInt) = f1(n)", "nested too deeply"),
    ("It holds one expression, and no `let`, no `?` and no call.", "function g(n: UInt) = let m = n", "expected a name"),
    ("It holds one expression, and no `let`, no `?` and no call.", "function g(n: UInt) = max ? { m <= n }", "a search with ? cannot stand inside of an expression"),
    ("It holds one expression, and no `let`, no `?` and no call.", "function g(n: UInt) = call asset.transfer(caller, n)", "expected a name"),
    ("These words have a meaning in one place, and are free as names everywhere else", "state value, to: UInt external f(from: UInt, any: UInt) { let of = from + any to = value value = of }", True),
    ("Only methods, parameters, names behind `let` and the fields of a record can be called `sum` or `nondecreasing`", "state sum: UInt", "sum has its own meaning"),
    ("Only methods, parameters, names behind `let` and the fields of a record can be called `sum` or `nondecreasing`",
     "entity Sheet(o: address) { nondecreasing: UInt } external sum(sum: UInt) { let nondecreasing = sum Sheet(caller).nondecreasing = nondecreasing }", True),
    ("Only methods, parameters, names behind `let` and the fields of a record can be called `sum` or `nondecreasing`", "function nondecreasing() = 1", "nondecreasing has its own meaning"),
    *[("`value`, `from`, `to`, `of` and `with` cannot be names of a `transition`.", f"transition {word}(n: UInt) {{ x = n }}", f"{word} cannot name a transition")
      for word in ("value", "from", "to", "of", "with")],
    *[("A name cannot be used twice: not for another `let`, and not if a parameter, a constant, a member of an `enum`, a field or a `relation` has it already.",
       f"const c = 1 relation r(address): UInt external f(n: UInt) {{ let m = n let {word} = 1 }}", f"{word} is already defined") for word in ("m", "n", "c", "buy", "x", "r")],
    ("another `if` can follow `else` directly", "external f(n: UInt) { if n > 5 { x = 1 } else if n > 2 { x = 2 } else { x = 3 } }", True),
    ("Every statement can stand in a branch, except `x = ?`",
     "transition t() { z[buy] += 1 } external payable f(n: UInt) { if n > 1 { let m = 2 * n require m < 9 else B() receive m of asset pay n of asset to caller send(caller, 1) emit Seen(m) t() x += 1 "
     "let k = max ? { 3 * k <= n } each s in Side { z[s] += k } if n > 2 { return 1 } } return 2 }", True),
    ("A name from a `let` in a branch ends with this branch", "external f(n: UInt) { if n > 1 { let m = 1 } return m }", "m was declared inside of a branch or a loop and ended with it"),
    ("It is the last statement of its block and needs a value", "external f() { return 1 x = 1 }", "nothing can follow return"),
    ("It is the last statement of its block and needs a value", "external f(n: UInt) { if n > 1 { return } x = n }", "expected an expression"),
    ("If one way through the method returns values, every way has to, with the same types", "external f(n: UInt) { if n > 1 { return n } }", "does not return a value on every path"),
    ("If one way through the method returns values, every way has to, with the same types", "external f(n: UInt) { if n > 1 { return n } return caller }", "different return types"),
    ("A block for its effect alone holds no `return`.", "external f(n: UInt) { each k in Side { let m = n + 1 require m > 2 receive n of asset emit Seen(m) if n > 5 { z[k] += m } } }", True),
    ("A block for its effect alone holds no `return`.", "external f() { each k in Side { return 1 } }", "a return inside each"),
    ("Write `if n > 5 { x = n } else { x = 0 }`.", "external f(n: UInt) { if n > 5 { x = n } else { x = 0 } }", True),
    ("the build has to prove that they do not, for example from `require a != b`", "external f(a: address, b: address) { require a != b Member(a).units = 1 Member(b).units = 2 }", True),
    ("For the sum of one class use [the general form](#the-sum-over-a-part-of-the-records)", "enum Class { senior, junior } entity Saver(owner: address) { units: UInt[Class] } invariant sum(Saver.units[senior]) == x",
     "expected a table or Entity.field inside sum"),
    ("For the sum of one class use [the general form](#the-sum-over-a-part-of-the-records)",
     "enum Class { senior, junior } entity Saver(owner: address) { units: UInt[Class] } invariant sum m in Saver { m.units[Class.junior] } == x", True),
    ("With any other number of digits it is a number, which is no `bytes32`.", "external f(h: bytes32) { require h != 0x1234 }", "A bytes32 is written as 0x with 64 hexadecimal digits"),
    ("It is no number: nothing adds two of them, and the empty one is `bytes32(\"\")` and not `0`.", "external f(h: bytes32) { require h != 0 }", "bytes32 and a number cannot be compared. The empty bytes32 is `bytes32(\"\")`"),
    ("`0x` with 64 hexadecimal digits is a `bytes32`", f"external f(n: uint256) {{ require n != 0x{1:064x} }}", "a number and bytes32 cannot be compared"),
    ("An address is no number, so it is compared with `zero` and not with 0", "external f(a: address) { require 0 != a }", "a number and address cannot be compared. The empty address is `zero`"),
    ("| `bytes32` | 32 bytes | `bytes32(\"\")` |", "state h: bytes32 external f(a: address, b: bytes32) { require a != zero && b != bytes32(\"\") h = b }", True),
    ("It stands above the methods and transitions that use it, and it cannot use itself.", "external f(n: UInt) = worth(n) " + WORTH, "declared before it is used"),
    ("It stands above the methods and transitions that use it, and it cannot use itself.", "transition g(n: UInt) { let m = worth(n) return m } " + WORTH, "declared before it is used"),
    ("Its parameters need types.", "transition g(n) { x = n }", "the parameter n needs a type"),
    ("is the whole right side of `let`, `=`, `+=`, `-=` or `return`",
     WORTH + "transition split(n: UInt) { return (n, 2 * n) } external f(n: UInt) { let y = worth(n) let (a, b) = split(n) x += worth(n) return worth(a + b + y) }", True),
    ("It cannot stand inside an expression, so give its result a name first.", WORTH + "external f(n: UInt) { let y = 1 + worth(n) }", "a transition is declared before it is used"),
    ("It cannot stand inside an expression, so give its result a name first.", WORTH + "external f(n: UInt) { require worth(n) > 1 }", "a transition is declared before it is used"),
    ("It knows the fields and constants, `caller`, `now` and `paid`, but not the names of the method that uses it.", "const c = 1 transition g() { x = c + now + paid Member(caller).units = 1 } external payable f() { g() }", True),
    ("It knows the fields and constants, `caller`, `now` and `paid`, but not the names of the method that uses it.", "transition g() { x = n } external f(n: UInt) { g() }", "unknown name n"),
    ("`x = max ? { c }` is short for a `let` and an assignment.", "external f(n: UInt) { let m = min ? { 2 * m >= n } x = max ? { x <= m } }", True),
    ("For a field of a record use a `let`: `let n = max ? { … }` and then `me.units = n`.", "external f(n: UInt) { Member(caller).units = max ? { m <= n } }", "name the unknown with let first"),
    ("For a field of a record use a `let`: `let n = max ? { … }` and then `me.units = n`.", "external f(n: UInt) { let me = Member(caller) let m = max ? { 2 * m <= n } me.units = m }", True),
    ("`1 + max ? { … }` and `if c then a else max ? { … }` are errors", "external f(n: UInt) { let m = 1 + min ? { m >= n } }", "a search with ? cannot stand inside of an expression"),
    ("`1 + max ? { … }` and `if c then a else max ? { … }` are errors", "external f(n: UInt) { let m = if n > 1 then n else max ? { m <= n } }", "a search with ? cannot stand inside of an expression"),
    ("An unknown is not part of an expression.", "external f(n: UInt) { require n < max ? { m <= n } }", "a search with ? cannot stand inside of an expression"),
    ("the reason belongs to the answer `false`", "external f(n: UInt) { require call asset.transfer(caller, n) else B() }", True),
    ("It stands directly behind the call", "external f(n: UInt) { let ok = call asset.transfer(caller, n) else B() require ok }", True),
    ("and behind `send`, `pay`, `receive` and `create`", "external f(n: UInt) { receive n of asset else B() }", True),
    ("and behind `send`, `pay`, `receive` and `create`", "external f(n: UInt) { pay n of asset else B() }", True),
    ("and behind `send`, `pay`, `receive` and `create`", "external f(n: UInt) { send(caller, n) else B() }", True),
    ("`==` and `!=` compare an endpoint with another one, a record, `caller`, `self` and `zero`, also in the constructor",
     "constructor(a: Asset, b: Other) { require a != b && a != Member(caller) && a != caller && a != self && a != zero asset = a }", True),
    ("| An [`endpoint`](calls.md) | `address` |", "abi { view asset asset(): address }", True),
    ("The parentheses belong to an error, also without values", "error C", "expected ("),
    ("The parentheses belong to an error, also without values", "external f() { require false else B }", "expected ("),
]
# A sentence, a body, the arguments of `f`, the state, the ether, and the result or a list with the data of the revert.
# The caller is 1 and has ether, and `asset` is an ordinary token.
PLAYED = [
    ("| An argument | Every `uint256` is accepted | A larger number reverts |", "external f(n: uint8) = n", [300], {}, 0, [None]),
    ("| A result, an event, an argument of a call | A value of 2^256 or more reverts | A value that does not fit reverts |", "external f(n: UInt): uint8 { return n }", [300], {}, 0, [None]),
    ("| A field | Never makes a call revert. The build has to prove that it fits the storage | A value that does not fit reverts |", "state small: uint8 external f(n: UInt) { small = n }", [300], {}, 0, [None]),
    ("To round up, write `(a + b - 1) / b`", "function up(a: UInt, b: UInt) = (a + b - 1) / b external f(a: UInt, b: UInt) = up(a, b)", [7, 3], {}, 0, 3),
    ("To round up, write `(a + b - 1) / b`", "function up(a: UInt, b: UInt) = (a + b - 1) / b external f(a: UInt, b: UInt) = up(a, b)", [6, 3], {}, 0, 2),
    ("If there is no such number, the call reverts without data.", "external f(n: UInt) { let m = max ? { m * n <= 9 } return if n > 0 then m else 0 }", [0], {}, 0, [None]),
    ("If the call shall not revert where the number is not needed, put the `let` into a branch.", "external f(n: UInt) { if n > 0 { let m = max ? { m * n <= 9 } return m } return 0 }", [0], {}, 0, 0),
    ("If the call shall not revert where the number is not needed, put the `let` into a branch.", "external f(n: UInt) { if n > 0 { let m = max ? { m * n <= 9 } return m } return 0 }", [2], {}, 0, 4),
    ("Its `return` ends the transition, and not the method.", "transition g(n: UInt) { if n > 3 { return 1 } return 2 } external f(n: UInt) { let m = g(n) return 10 * m }", [7], {}, 0, 10),
    ("Both can use the same names for their own values.", "transition g(n: UInt) { let m = 2 * n return m } external f(n: UInt) { let m = 7 let k = g(m) return (n, m, k) }", [1], {}, 0, (1, 7, 14)),
    ("Its changes belong to the method.", "transition g(n: UInt) { x += n } external f(n: UInt) { let before = x g(n) g(n) return before }", [5], {"x": 3}, 0, 3),
    ("The error with its values, declared as `error NotEnough(UInt)`", "external f(n: UInt) { require n > 5 else A(n) }", [2], {}, 0, [["error", "A", [2]]]),
    ("The four bytes of the error, declared as `error NoNotice()`", "external f(n: UInt) { require n > 5 else B() }", [2], {}, 0, [["error", "B", []]]),
    ("`Error(string)`, as in Solidity", "external f(n: UInt) { require n > 5 else \"too small\" }", [2], {}, 0, [["text", "too small"]]),
    ("| `require c`, and every other reason | None |", "external f(n: UInt) { require n > 5 }", [2], {}, 0, [None]),
    ("| `require c`, and every other reason | None |", "external f(n: UInt) where n > 5 { require n > 9 else B() }", [2], {}, 0, [None]),
    ("**An error whose values have no value gives no data.** The same holds if one does not fit its type.", "external f(n: UInt) { require n > 5 else A(n - 5) }", [2], {}, 0, [None]),
    ("**An error whose values have no value gives no data.** The same holds if one does not fit its type.", "external f(n: UInt) { require n > 5 else A(n + 2^256) }", [2], {}, 0, [None]),
    ("1. The arguments and the ether. 2.", "external f(n: UInt) { require n > 5 else B() }", [2], {}, 1, [None]),
    ("2. The statements in the order of the text", "external f(n: UInt) { require n > 5 else A(n) require n > 9 else B() }", [2], {}, 0, [["error", "A", [2]]]),
    ("2. The statements in the order of the text", "external f(n: UInt) { require n > 5 else A(n) require n > 9 else B() }", [7], {}, 0, [["error", "B", []]]),
    ("So `left -= count` with too large a `count` loses against a `require` further down.", "external f(n: UInt) { x -= n require n < 5 else B() }", [7], {"x": 3}, 0, [["error", "B", []]]),
    ("3. The changes of the fields. They come last", "external f(n: UInt) { x -= n require n < 9 else B() }", [7], {"x": 3}, 0, [None]),
    ("3. The changes of the fields. They come last", "external f(n: UInt) { Member(caller).units += n }", [7], {("Member.units", 1): 2**256 - 1}, 0, [None]),
    ("Only `during` behind a [call](calls.md) or a payment checks the changes above it at once", "external g() { } external f(n: UInt) { x -= n let _ = call asset.transfer(self, 0) during (g) require n < 5 else B() }", [7], {"x": 3}, 0, [None]),
    ("Only `during` behind a [call](calls.md) or a payment checks the changes above it at once", "external g() { } external f(n: UInt) { x -= n send(caller, 0) during (g) require n < 5 else B() }", [7], {"x": 3}, 0, [None]),
    ("Only `during` behind a [call](calls.md) or a payment checks the changes above it at once", "external g() { } external f(n: UInt) { x -= n let _ = call asset.transfer(self, 0) require n < 5 else B() }", [7], {"x": 3}, 0, [["error", "B", []]]),
    ("An expression without a value counts where it stands.", "external f(a: UInt, b: UInt) { require a - b > 0 else B() }", [2, 7], {}, 0, [None]),
    ("This method never gives its error, because `price - cost` has no value first", "external f(a: UInt, b: UInt) { let left = a - b require a > b else B() return left }", [2, 7], {}, 0, [None]),
    ("Write the `require` above the `let`.", "external f(a: UInt, b: UInt) { require a > b else B() let left = a - b return left }", [2, 7], {}, 0, [["error", "B", []]]),
    ("Write the `require` above the `let`.", "external f(a: UInt, b: UInt) { require a > b else B() let left = a - b return left }", [7, 2], {}, 0, 5),
]
# A sentence about the list of reasons, a body, and a part of the list.
LISTED = [
    ("| A field | Never makes a call revert. The build has to prove that it fits the storage | A value that does not fit reverts |", "external f(n: UInt) { Member(caller).units += n }", "the new Member(caller).units is not below 2^256"),
    ("`now - start` has no value if `start` lies in the future.", "state start: uint256 external open() { start = now } external f() = now - start", "now < start, so the difference is undefined"),
]
# A token that can also refuse, with false or with a text of its own.
TOKEN = """contract Token {
  entity Holder(who: address) { balance: uint256 }
  state mode: UInt
  external transfer(to: Holder, amount: UInt) {
    require mode != 2 else "this token is closed"
    if mode == 1 { return false }
    Holder(caller).balance -= amount
    to.balance += amount
    return true
  }
  external transferFrom(from: Holder, to: Holder, amount: UInt) {
    require mode != 2 else "this token is closed"
    if mode == 1 { return false }
    from.balance -= amount
    to.balance += amount
    return true
  }
}
"""


def specs(texts):
    """The specification of each source, or the message that refuses it."""
    with tempfile.TemporaryDirectory() as tmp:
        files = [Path(tmp) / f"{k}.hence" for k in range(len(texts))]
        for file, text in zip(files, texts):
            file.write_text(text)
        lean = lambda *args: subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", *map(str, args)], cwd=ROOT, capture_output=True, text=True)
        said = lean("--check", *files).stdout.splitlines()
        if len(said) != len(files):
            raise SystemExit(f"checked {len(said)} of {len(files)} sources")
        good = [f for f, row in zip(files, said) if row.startswith("ok")]
        run = lean(*good)
        rows, rest = [], run.stdout.strip()
        while rest:
            row, end = json.JSONDecoder().raw_decode(rest)
            rows, rest = [*rows, row], rest[end:].lstrip()
        if run.returncode or len(rows) != len(good):
            raise SystemExit(f"exported {len(rows)} of {len(good)} sources: {run.stderr[-500:]}")
        found = dict(zip(good, rows))
    return [found.get(file, row) for file, row in zip(files, said)]


def play(world, address, name, args, value=0, sender=1):
    """The result, or a list with the data of the revert."""
    try:
        return world.call(sender, address, name, *args, value=value)
    except Revert as e:
        return [e.why]


def club(spec):
    """The example of the page. A member asks, waits for ten days and takes a share of the pool."""
    w = World(time=1000)
    a = w.install(spec)
    w.ether |= {1: 100, 2: 100}
    first = [play(w, a, "join", [], 30), play(w, a, "join", [], 70, sender=2), play(w, a, "quote", [10]), play(w, a, "leave", [])]
    w.time = 2000
    w.at[a].state["pool", ()] = 111  # as after a gain
    asked = [play(w, a, "ask", []), play(w, a, "leave", [])]
    w.ether[a], w.time = 111, 2000 + 10 * DAY
    logs = len(w.logs)
    left = [play(w, a, "leave", []), [vs for _, _, *vs in w.logs[logs:]], play(w, a, "leave", [])]
    state = {k: n for k, n in w.at[a].state.items() if n}
    return first, asked, left, state


CLUB = ([(), (), 10, [["error", "NoNotice", []]]], [(), [["error", "TooEarly", [2000 + 10 * DAY]]]],
        [33, [[1, 30]], [["error", "NoNotice", []]]], {("Member.units", (2,)): 70, ("issued", ()): 70, ("pool", ()): 78})


def refusals(spec, token):
    """What a caller of Refusals sees while its token works, answers false and reverts."""
    w = World()
    asset, coupon = w.install(token, {("Holder.balance", 1): 10**6}), w.install(token, {("Holder.balance", 1): 1})
    a = w.deploy(spec, 1, asset, coupon)
    calls = [(2, 0), (200, 0), (2, 1)]
    rows = {}
    for mode in range(3):
        w.at[asset].state["mode", ()] = mode
        rows[mode] = [play(w, a, "buy", call) for call in calls]
    try:
        w.deploy(spec, 1, asset, asset)
    except Revert as e:
        rows["twice"] = e.why
    return rows, w.at[a].state["sales", ()], play(w, a, "asset", []) == asset


REFUSALS = ({0: [20, 1600, 18], 1: [[None], [None], [["error", "NotPaid", [18]]]], 2: [[None]] * 3, "twice": ["error", "SameToken", []]}, 1638, True)


def main():
    pages = {p.name: p.read_text() for p in sorted((ROOT / "docs/reference").glob("*.md"))}
    flat, failures = " ".join(" ".join(pages.values()).split()), []
    failures += [f"no page says: {text}" for text in {row[0]: 0 for row in (*READ, *PLAYED, *LISTED)} if text not in flat]
    # The table names exactly the words that the parser keeps for itself.
    table = pages["index.md"].partition("cannot be names:")[2].partition("free as names")[0]
    listed = [w for row in re.findall(r"^\| (`.*?) \|", table, re.M) for w in re.findall(r"`(\w+)`", row)]
    kept = re.findall(r'"(\w+)"', re.search(r"def reserved : List String :=\s*\[(.*?)\]", (ROOT / "Hence/Core/Spec/Parse.lean").read_text(), re.S)[1])
    if sorted(listed) != sorted(kept):
        failures.append(f"reserved words that only the page or only the parser has: {sorted(set(listed) ^ set(kept))}")
    example = (ROOT / "tests/core/small/Club.hence").read_text()
    body = lambda text: OUTSIDE + "contract C { " + BASE + text + " }"
    found = specs([*(body(row[1]) for row in READ), *(body(f"external f({w}: UInt) {{ }}") for w in listed), *(body(row[1]) for row in PLAYED),
                   example, (ROOT / "tests/core/small/Refusals.hence").read_text(), TOKEN])
    refused = READ + [("These words belong to the language and cannot be names", w, f"expected a name, found {w}") for w in listed]
    for (text, source, expected), got in zip(refused, found):
        if isinstance(got, dict) != (expected is True) or expected is not True and expected not in got:
            failures.append(f"{text}\n    {source}\n    expected: {expected}\n    got: {'a specification' if isinstance(got, dict) else got}")
    for (text, source, args, state, value, expected), spec in zip(PLAYED, found[len(refused):]):
        if not isinstance(spec, dict):
            failures.append(f"{source}\n    {spec}")
            continue
        w = World()
        w.ether[1] = 10**18
        a = w.install(spec, {("asset",): w.install(found[-1])} | {k if isinstance(k, tuple) else (k,): n for k, n in state.items()})
        got = play(w, a, "f", args, value)
        if got != expected:
            failures.append(f"{text}\n    {source}, f{tuple(args)}\n    expected: {expected}\n    got: {got}")
    for text, source, expected in LISTED:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "C.hence").write_text(body(source))
            got = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", "--reverts", Path(tmp) / "C.hence"], cwd=ROOT, capture_output=True, text=True).stdout
        if expected not in got:
            failures.append(f"{text}\n    {source}\n    expected: {expected}\n    got: {got}")
    for name, got, expected in (("Club", club(found[-3]), CLUB), ("Refusals", refusals(found[-2], found[-1]), REFUSALS)):
        if got != expected:
            failures.append(f"{name}\n    expected: {expected}\n    got: {got}")
    for f in failures:
        print("FAIL", f)
    print(f"{len(READ) + len(LISTED)} sentences and {len(listed)} words against the parser, {len(PLAYED)} sentences and 2 contracts against the interpreter, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
