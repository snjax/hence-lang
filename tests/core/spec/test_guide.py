#!/usr/bin/env python3
"""The answers of docs/core-language.md to questions of authors who saw only the documentation.

Each row has a sentence of the page and a source that shows it: the parser accepts it, refuses it with a message, or
the interpreter plays a call with the expected result or data of a revert. A changed sentence is not found any more, so
its row has to be checked again. The complete example of the page is also proved, as tests/core/small/Club.hence.

Every complete contract on any page is compiled, without a proof. If a page shows a rejection below it, it has to be
refused with this message."""
import json, re, subprocess, sys, tempfile
from pathlib import Path

from simulate import Revert, World

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from backend.core import codegen, stock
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
        *(("`uint8` to `uint256` would set no limit there and are refused.", size, body.replace("uint", size)) for size in ("uint8", "uint128", "uint256") for body in (
            "external f() { let a: uint = 300 }", "function g(n: uint) = n", "transition g(n: uint) { x = n }", "curve root(a: uint) = r { r^2 == a }")),
        ("Smaller types such as `uint8` are refused, because nothing would check them.", "uint8", "entity P(id: uint8) { n: UInt }"),
        ("Smaller types such as `uint8` are refused, because nothing would check them.", "uint248", "relation r(address, uint248): UInt"))],
    ("Write `UInt`, and state the limit", "function g(n: UInt) = n curve root(a: UInt) = r { r^2 == a } transition t(n: UInt) { x = n } external f(n: UInt) { let a: UInt = g(n) t(a) }", True),
    ("As a key, `uint256` means the same as `UInt`", "entity P(id: uint256) { n: UInt } relation r(P, uint256): UInt external f(p: P) { r(p, 3) = P(7).n }", True),
    ("a number is no `bool` and no `address`", "function g(a: bool) = a external f(n: UInt) { require g(n) }", "argument a of g: expected a condition, found a number"),
    ("a number is no `bool` and no `address`", "function g(a: address) = a external f(n: UInt) = g(n)", "argument a of g: expected address, found a number"),
    ("a number is no `bool` and no `address`", "transition g(a: address) { } external f(n: UInt) { g(n) }", "expected address, found a number"),
    ("A parameter of a `function` or `curve` can stand without a type and then takes any value.", "function g(a, b) = a == b external f(n: UInt, s: Side) { require g(n, 1) && g(caller, zero) && g(s, buy) && g(true, true) }", True),
    ("Such a record can be used as its number", "entity P(id: UInt) { n: UInt } function g(n: UInt) = n + 1 external f(p: P) = g(p)", True),
    ("The fields of an `entity` can share a line or have a line each.", "entity P(id: UInt) { to: address amount: UInt }", True),
    ("The fields of an `entity` can share a line or have a line each.", "entity P(id: UInt) { to: address\n amount: UInt }", True),
    ("names a value, without a type", "const NOTICE = 10 * 86400 external f() = NOTICE", True),
    ("names a value, without a type", "const NOTICE: UInt = 10", "expected ="),
    *[("Conditions use `==`, `!=`, `<`, `<=`, `>`, `>=`, `!`, `&&` and `||`.", body, "a condition compares two values with ==") for body in (
        "invariant x = 1", "invariant each m: Member, m.units = x", "external f(n: UInt) { require x = n x = n }", "external f(n: UInt) { if x = n { x = 1 } }",
        "external f(n: UInt) = if x = n then 1 else 2", "external f(n: UInt) { let m = min ? { 2 * m = n } x = m }")],
    *[("so a limit such as `sum(Member.shares) <= supply` is refused", f"invariant {rule}", "a sum over all records adds up one field and stands alone before =") for rule in (
        "sum(Member.units) <= x", "x = sum(Member.units)", "x >= sum(Member.units)", "sum(Member.units) + 1 = x", "sum(Member.units) = sum(Member.units)", "sum(Member.units + 1) = x")],
    ("Keep the sum in a field and limit that field", "state all: uint256 invariant sum(Member.units) = all invariant all <= x external f(n: UInt) { Member(caller).units -= n all = ? }", True),
    ("A condition for every member of a finite set.", "invariant each s: Side, z[s] <= x", "Side is an enum, write `each s in Side { … }`"),
    ("A condition for every member of a finite set.", "invariant each s in Side { z[s] <= x }", True),
    ("Nothing runs over all accounts, except `sum` in an invariant.", "external f() { each m in Member { x += 1 } }", "Member is an entity. Only an invariant covers all its records, as in `each x: Member, …`"),
    ("It is a number, an address, a text, `true`, `false` or a member of an `enum`.",
     "const a = 0x70997970c51812dc3a010c7d01b50e0d17dc79c8 const b = \"text\" const c = true const d = false const e = sell external f(s: Side) { require s == e && c && !d && caller == a }", True),
    ("A number can be computed with `+`, `-`, `*`, `/` and `^`, also from constants declared above it.", "const a = 2^8 - 6 / 2 const b = a * a + 1 external f() = b", True),
    ("also from constants declared above it", "const a = b const b = 1", "unknown name b"),
    ("A number can be computed with `+`, `-`, `*`, `/` and `^`", "const a = 7 % 3", "a is not constant"),
    ("`const unit[Side] = [1, 10^12]` gives one value to each member of a finite set", "const unit[Side] = [1, 10^12] external f(s: Side) = unit[s]", True),
    ("other functions in any order, but not itself", "function f1(n: UInt) = f2(n) + 1 function f2(n: UInt) = 2 * n external f(n: UInt) = f1(n)", True),
    ("other functions in any order, but not itself", "function f1(n: UInt) = f1(n) external f(n: UInt) = f1(n)", "nested too deeply"),
    ("It can have parameters, also records", "function full(m: Member, n: UInt) = m.units >= n external f(n: UInt) { require full(Member(caller), n) }", True),
    ("The formula can be a condition, as in `function open() = now < end`.", "state end: uint256 function open() = now < end external f() { require open() && !!open() }", True),
    ("A function holds no `let`, no `?` and no call.", "function g(n: UInt) = let m = n", "expected a name"),
    ("A function holds no `let`, no `?` and no call.", "function g(n: UInt) = max ? { m <= n }", "a search with ? cannot stand inside of an expression"),
    ("A function holds no `let`, no `?` and no call.", "function g(n: UInt) = call asset.transfer(caller, n)", "expected a name"),
    ("a [transition](#shared-formulas-and-statements) can" .replace("a [", "A ["), WORTH + "transition g(n: UInt) { let m = n receive m of asset }", True),
    ("Every other word is free, also `value`, `from`, `to` and `paid`, with two exceptions", "state value, to: UInt external f(from: UInt, paid: UInt) { let of = from + paid value = of to = value }", True),
    ("a declaration cannot be called `sum` or `nondecreasing`", "state sum: UInt", "sum has its own meaning"),
    ("a declaration cannot be called `sum` or `nondecreasing`", "function nondecreasing() = 1", "nondecreasing has its own meaning"),
    *[("a transition cannot be called `value`, `from`, `to` or `of`", f"transition {word}(n: UInt) {{ x = n }}", f"{word} cannot name a transition")
      for word in ("value", "from", "to", "of")],
    *[("cannot repeat a name that is in use there: that of another `let`, a parameter, a constant, a member of an `enum`, a `state` field or a `relation`",
       f"const c = 1 relation r(address): UInt external f(n: UInt) {{ let m = n let {word} = 1 }}", f"{word} is already defined") for word in ("m", "n", "c", "buy", "x", "r")],
    ("Another `if` can follow `else` directly", "external f(n: UInt) { if n > 5 { x = 1 } else if n > 2 { x = 2 } else { x = 3 } }", True),
    ("Every statement can stand in a branch, also `let`, `return`, `emit`, a payment and another `if`.",
     "transition t() { z[buy] += 1 } external payable f(n: UInt) { if n > 1 { let m = 2 * n require m < 9 else B() receive m of asset pay n of asset to caller send(caller, 1) emit Seen(m) t() x += 1 "
     "let k = max ? { 3 * k <= n } each s in Side { z[s] += k } if n > 2 { return 1 } } return 2 }", True),
    ("A name from a `let` in a branch ends with this branch", "external f(n: UInt) { if n > 1 { let m = 1 } return m }", "m was declared inside of a branch or a loop and ended with it"),
    ("`return` is the last statement of its block and needs a value", "external f() { return 1 x = 1 }", "nothing can follow return"),
    ("`return` is the last statement of its block and needs a value", "external f(n: UInt) { if n > 1 { return } x = n }", "expected an expression"),
    ("If one way through a method returns values, every way has to, with the same types.", "external f(n: UInt) { if n > 1 { return n } }", "does not return a value on every path"),
    ("If one way through a method returns values, every way has to, with the same types.", "external f(n: UInt) { if n > 1 { return n } return caller }", "different return types"),
    ("`each k in Side { ... }` holds everything but `return`.", "external f(n: UInt) { each k in Side { let m = n + 1 require m > 2 receive n of asset emit Seen(m) if n > 5 { z[k] += m } } }", True),
    ("`each k in Side { ... }` holds everything but `return`.", "external f() { each k in Side { return 1 } }", "a return inside each"),
    ("the source is rejected with both lines", "external f(n: UInt) {\n x = 0\n if n > 5 { x = n } }", "f changes x twice on one way, here and in line "),
    ("Write `if n > 5 { x = n } else { x = 0 }` instead.", "external f(n: UInt) { if n > 5 { x = n } else { x = 0 } }", True),
    ("the build has to prove that the two do not meet", "external f(a: address, b: address) { require a != b Member(a).units = 1 Member(b).units = 2 }", True),
    ("`sum(Saver.units[senior])` is refused", "enum Class { senior, junior } entity Saver(owner: address) { units: UInt[Class] } invariant sum(Saver.units[senior]) = x",
     "expected a table or Entity.field inside sum"),
    ("and a line for each, such as `invariant sum(Saver.senior) = seniorIssued`",
     "entity Saver(owner: address) { senior, junior: uint256 } state seniorIssued, juniorIssued: uint256 invariant sum(Saver.senior) = seniorIssued invariant sum(Saver.junior) = juniorIssued", True),
    ("neither can be compared with 0", "external f(h: bytes32) { require h != 0 }", "bytes32 and a number cannot be compared. The empty bytes32 is `bytes32(\"\")`"),
    ("neither can be compared with 0", "external f(a: address) { require 0 != a }", "a number and address cannot be compared. The empty address is `zero`"),
    ("An empty address is `zero` and an empty `bytes32` is `bytes32(\"\")`", "state h: bytes32 external f(a: address, b: bytes32) { require a != zero && b != bytes32(\"\") h = b }", True),
    ("Declare a transition above the methods and transitions that use it.", "external f(n: UInt) = worth(n) " + WORTH, "declared before it is used"),
    ("Declare a transition above the methods and transitions that use it.", "transition g(n: UInt) { let m = worth(n) return m } " + WORTH, "declared before it is used"),
    ("Its parameters need types.", "transition g(n) { x = n }", "parameters need types"),
    ("`let x = worth(n)`, `let (a, b) = split(n)`, `total += worth(n)` or `return worth(n)`",
     WORTH + "transition split(n: UInt) { return (n, 2 * n) } external f(n: UInt) { let y = worth(n) let (a, b) = split(n) x += worth(n) return worth(a + b + y) }", True),
    ("It cannot stand inside a formula or a `require`, so give its result a name first.", WORTH + "external f(n: UInt) { let y = 1 + worth(n) }", "a transition is declared before it is used"),
    ("It cannot stand inside a formula or a `require`, so give its result a name first.", WORTH + "external f(n: UInt) { require worth(n) > 1 }", "a transition is declared before it is used"),
    ("It knows the fields, constants, `caller`, `now` and `paid`, but not the names of the method.", "const c = 1 transition g() { x = c + now + paid Member(caller).units = 1 } external payable f() { g() }", True),
    ("It knows the fields, constants, `caller`, `now` and `paid`, but not the names of the method.", "transition g() { x = n } external f(n: UInt) { g() }", "unknown name n"),
    ("An unknown needs a `let` or a field of its own.", "external f(n: UInt) { let m = min ? { 2 * m >= n } x = max ? { x <= m } }", True),
    ("For a field of a record choose a number first, `let n = max ? { ... }`, and then write `me.units = n`.", "external f(n: UInt) { Member(caller).units = max ? { m <= n } }", "name the unknown with let first"),
    ("For a field of a record choose a number first, `let n = max ? { ... }`, and then write `me.units = n`.", "external f(n: UInt) { let me = Member(caller) let m = max ? { 2 * m <= n } me.units = m }", True),
    ("`if c then a else max ? { ... }` is an error, and so is `1 + min ? { ... }`.", "external f(n: UInt) { let m = 1 + min ? { m >= n } }", "a search with ? cannot stand inside of an expression"),
    ("`if c then a else max ? { ... }` is an error, and so is `1 + min ? { ... }`.", "external f(n: UInt) { let m = if n > 1 then n else max ? { m <= n } }", "a search with ? cannot stand inside of an expression"),
    ("The same holds in a `require` and in a `function`.", "external f(n: UInt) { require n < max ? { m <= n } }", "a search with ? cannot stand inside of an expression"),
    ("The short forms and `send` cannot name an error.", "external f(n: UInt) { receive n of asset else B() }", "expected a name, found else"),
    ("The short forms and `send` cannot name an error.", "external f(n: UInt) { pay n of asset else B() }", "expected a name, found else"),
    ("The short forms and `send` cannot name an error.", "external f(n: UInt) { send(caller, n) else B() }", "expected a name, found else"),
    ("`==` and `!=` compare it with another endpoint, a record, `caller`, `self` and `zero`, also in the constructor",
     "constructor(a: Asset, b: Other) { require a != b && a != Member(caller) && a != caller && a != self && a != zero asset = a }", True),
    ("`view asset` in the `abi` section returns its address.", "abi { view asset asset(): address }", True),
    ("The parentheses are needed, also in `else NoNotice()`", "error C", "expected ("),
    ("The parentheses are needed, also in `else NoNotice()`", "external f() { require false else B }", "expected ("),
]
# A sentence, a body, the arguments of `f`, the state, the ether, and the result or a list with the data of the revert.
# The caller is 1 and has ether, and `asset` is an ordinary token.
PLAYED = [
    ("Numbers below the limit, in arguments, results and fields.", "external f(n: uint8) = n", [300], {}, 0, [None]),
    ("Numbers below the limit, in arguments, results and fields.", "external f(n: UInt): uint8 { return n }", [300], {}, 0, [None]),
    ("Numbers below the limit, in arguments, results and fields.", "state small: uint8 external f(n: UInt) { small = n }", [300], {}, 0, [None]),
    ("To round up, write `(a + b - 1) / b`.", "function up(a: UInt, b: UInt) = (a + b - 1) / b external f(a: UInt, b: UInt) = up(a, b)", [7, 3], {}, 0, 3),
    ("To round up, write `(a + b - 1) / b`.", "function up(a: UInt, b: UInt) = (a + b - 1) / b external f(a: UInt, b: UInt) = up(a, b)", [6, 3], {}, 0, 2),
    ("If it has no solution, the call reverts, also if the next line would not need it.", "external f(n: UInt) { let m = max ? { m * n <= 9 } return if n > 0 then m else 0 }", [0], {}, 0, [None]),
    ("To avoid that, put its `let` into a branch of an `if` statement.", "external f(n: UInt) { if n > 0 { let m = max ? { m * n <= 9 } return m } return 0 }", [0], {}, 0, 0),
    ("To avoid that, put its `let` into a branch of an `if` statement.", "external f(n: UInt) { if n > 0 { let m = max ? { m * n <= 9 } return m } return 0 }", [2], {}, 0, 4),
    ("Its `return` ends only the transition.", "transition g(n: UInt) { if n > 3 { return 1 } return 2 } external f(n: UInt) { let m = g(n) return 10 * m }", [7], {}, 0, 10),
    ("Both can use the same names for their own values.", "transition g(n: UInt) { let m = 2 * n return m } external f(n: UInt) { let m = 7 let k = g(m) return (n, m, k) }", [1], {}, 0, (1, 7, 14)),
    ("Its changes belong to the method and happen with all others at the end.", "transition g(n: UInt) { x += n } external f(n: UInt) { g(n) g(n) return x }", [5], {"x": 3}, 0, 3),
    ("The error with its values.", "external f(n: UInt) { require n > 5 else A(n) }", [2], {}, 0, [["error", "A", [2]]]),
    ("or without values as `error NoNotice()`", "external f(n: UInt) { require n > 5 else B() }", [2], {}, 0, [["error", "B", []]]),
    ("`Error(string)`, as in Solidity", "external f(n: UInt) { require n > 5 else \"too small\" }", [2], {}, 0, [["text", "too small"]]),
    ("| Any other | None |", "external f(n: UInt) { require n > 5 }", [2], {}, 0, [None]),
    ("| Any other | None |", "external f(n: UInt) where n > 5 { require n > 9 else B() }", [2], {}, 0, [None]),
    ("If the values of an error have no value themselves or do not fit their types, the call reverts without data.", "external f(n: UInt) { require n > 5 else A(n - 5) }", [2], {}, 0, [None]),
    ("If the values of an error have no value themselves or do not fit their types, the call reverts without data.", "external f(n: UInt) { require n > 5 else A(n + 2^256) }", [2], {}, 0, [None]),
    ("the first one counts: the calldata and the ether", "external f(n: UInt) { require n > 5 else B() }", [2], {}, 1, [None]),
    ("then the statements in the order of the text", "external f(n: UInt) { require n > 5 else A(n) require n > 9 else B() }", [2], {}, 0, [["error", "A", [2]]]),
    ("then the statements in the order of the text", "external f(n: UInt) { require n > 5 else A(n) require n > 9 else B() }", [7], {}, 0, [["error", "B", []]]),
    ("So `x -= n` with too large an `n` loses against a `require` further down.", "external f(n: UInt) { x -= n require n < 5 else B() }", [7], {"x": 3}, 0, [["error", "B", []]]),
    ("Changes come last.", "external f(n: UInt) { x -= n require n < 9 else B() }", [7], {"x": 3}, 0, [None]),
    ("Changes come last.", "external f(n: UInt) { Member(caller).units += n }", [7], {("Member.units", 1): 2**256 - 1}, 0, [None]),
    ("Only a call with `during` checks the changes above it at once.", "external g() { } external f(n: UInt) { x -= n let ok = call asset.transfer(self, 0) during (g) require n < 5 else B() }", [7], {"x": 3}, 0, [None]),
    ("Only a call with `during` checks the changes above it at once.", "external g() { } external f(n: UInt) { x -= n let ok = call asset.transfer(self, 0) require n < 5 else B() }", [7], {"x": 3}, 0, [["error", "B", []]]),
    ("`require a - b > 0 else TooSmall()` gives no data if `b` is greater than `a`", "external f(a: UInt, b: UInt) { require a - b > 0 else B() }", [2, 7], {}, 0, [None]),
    ("neither does a `let left = a - b` above the `require`", "external f(a: UInt, b: UInt) { let left = a - b require a > b else B() }", [2, 7], {}, 0, [None]),
    ("Write `require a > b else TooSmall()` first.", "external f(a: UInt, b: UInt) { require a > b else B() let left = a - b return left }", [2, 7], {}, 0, [["error", "B", []]]),
    ("Write `require a > b else TooSmall()` first.", "external f(a: UInt, b: UInt) { require a > b else B() let left = a - b return left }", [7, 2], {}, 0, 5),
]
# A message of docs/troubleshooting.md, and a body that gets it.
MESSAGES = [
    ("unknown function or transition worth, a transition is declared before it is used", WORTH + "external f(units: UInt) { require worth(units) > 0 }"),
    ("name the chosen number with let first", "external f(n: UInt) { return max ? { 2 * m <= n } }"),
    ("name the unknown with let first", "external f(n: UInt) { Member(caller).units = max ? { 2 * m <= n } }"),
    ("price is already defined", "state price: UInt external f(price: UInt) { }"),
]
# A sentence about the list of reasons, a body, and a part of the list.
LISTED = [
    ("The list of reasons to revert then says that a new amount may not fit.", "external f(n: UInt) { Member(caller).units += n }", "the new Member(msg.sender).units is not below 2^256"),
    ("The call reverts if `start` in `now - start` is later than the block.", "state start: uint256 external open() { start = now } external f() = now - start", "block.timestamp < start, so the difference is undefined"),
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


def samples():
    """Every contract that stands on a page as a whole: its place, the source, and the message below it if it is refused."""
    for page in (ROOT / "README.md", *sorted((ROOT / "docs").glob("*.md"))):
        text = page.read_text()
        for m in re.finditer(r"```hence\n(.*?)```\n(?:\s*```text\nRejected +\S+\n +line \d+: ([^\n]*)\n)?", text, re.S):
            name = re.search(r"^contract (\w+)", m[1], re.M)
            if name and "…" not in m[1]:
                yield f"{page.relative_to(ROOT)}, line {text[:m.start()].count(chr(10)) + 1}, {name[1]}", m[1], m[2]


def uncompiled(rows):
    """What the compiler does with samples in another way than their pages say."""
    for (place, _, expected), spec in zip(rows, specs([source for _, source, _ in rows])):
        try:
            got = codegen.compile(stock.lower(spec)[0], codegen.Options(packing=False)) and None if isinstance(spec, dict) else spec
        except Exception as e:
            got = f"{type(e).__name__}: {e}"
        if expected not in (got or "") if expected else got:
            yield f"{place}\n    expected: {expected or 'bytecode'}\n    got: {got or 'bytecode'}"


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
    page = (ROOT / "docs/core-language.md").read_text()
    flat, failures = " ".join(page.split()), []
    help_ = (ROOT / "docs/troubleshooting.md").read_text()
    failures += [f"the page does not say: {text}" for text in {row[0]: 0 for row in (*READ, *PLAYED, *LISTED)} if text not in flat]
    failures += [f"docs/troubleshooting.md has no message {text}" for text, _ in MESSAGES if f"`{text}`" not in help_]
    # The page names exactly the words that the parser keeps for itself.
    listed = re.findall(r"`(\w+)`", re.search(r"These words cannot be names: (.*?)\.\n", page)[1])
    kept = re.findall(r'"(\w+)"', re.search(r"def reserved : List String :=\s*\[(.*?)\]", (ROOT / "Hence/Core/Spec/Parse.lean").read_text(), re.S)[1])
    if sorted(listed) != sorted(kept):
        failures.append(f"reserved words that only the page or only the parser has: {sorted(set(listed) ^ set(kept))}")
    example = re.search(r"```hence\n(contract Club .*?)```", page, re.S)[1]
    mark, small = (ROOT / "tests/core/small/Club.hence").read_text().split("\n", 1)
    if mark != "// VERIFIED" or small != example:
        failures.append("tests/core/small/Club.hence is not the example of the page")
    body = lambda text: OUTSIDE + "contract C { " + BASE + text + " }"
    found = specs([*(body(row[1]) for row in (*READ, *MESSAGES)), *(body(f"external f({w}: UInt) {{ }}") for w in listed), *(body(row[1]) for row in PLAYED),
                   example, (ROOT / "tests/core/small/Refusals.hence").read_text(), TOKEN])
    refused = [*READ, *((text, source, text) for text, source in MESSAGES)] + [("These words cannot be names", w, f"expected a name, found {w}") for w in listed]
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
    whole = list(samples())
    failures += uncompiled(whole)
    if len(whole) < 12 or not any(expected for *_, expected in whole):
        failures.append(f"found only {len(whole)} complete contracts on the pages, or none that is refused")
    for f in failures:
        print("FAIL", f)
    print(f"{len(READ) + len(MESSAGES) + len(LISTED)} sentences and {len(listed)} words against the parser, {len(PLAYED)} sentences and 2 contracts against the interpreter, {len(whole)} complete contracts against the compiler, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
