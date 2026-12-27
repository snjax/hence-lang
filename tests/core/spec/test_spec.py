#!/usr/bin/env python3
"""Regression test of the Core specification parser and its JSON export.
Run after `lake build Hence.Core.Spec.Export Hence.Core.Spec.Reverts`.
With --update the golden files are rewritten."""
import json, re, subprocess, sys, tempfile
from pathlib import Path

import test_grammar
import test_language

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
GOLDEN = {"Token": "examples/fixed/Token.hence", "Limits": "examples/auto/Limits.hence"}
UNSUPPORTED = {
    "examples/core/tokens/FixedToken.hence",  # Lacks the constants that a token declares.
    "examples/core/tokens/ERC20.hence",  # An interface without a contract.
    "examples/theorems/ERC20.hence",  # The same.
}
# Files of one protocol, the main one first, and the expected report of --check without the folder.
PROTOCOLS = [
    ({"M.hence": '// main\nimport "lib/A.hence"\nimport "lib/B.hence" // both need C\ncontract M extends A { external h(n: UInt) = g(n) }',
      "lib/A.hence": 'import "C.hence"\ncontract A extends C { external f(a: UInt, b: UInt) = a - b }',
      "lib/B.hence": 'import "../lib/./C.hence"\ncontract B { }', "lib/C.hence": "contract C { function g(n) = 2 * n }"}, "ok  M.hence"),
    ({"M.hence": 'import "A.hence"\ncontract M { }', "A.hence": "\n\ncontract A { state x: Nope }"},
     "no  A.hence: line 3: unknown type Nope"),
    ({"M.hence": 'import "A.hence"\n\ncontract M { state x: Nope }', "A.hence": "contract A { }"},
     "no  M.hence: line 3: unknown type Nope"),
    ({"M.hence": 'import "A.hence"\ncontract M { external f() { let _ = create A() } }',
      "A.hence": "contract A { state x: Nope }"}, "no  A.hence: line 1: unknown type Nope"),
    ({"M.hence": 'import "A.hence"\ncontract M extends A { state x: UInt }', "A.hence": "contract A { external view f() = x }"},
     "ok  M.hence"),
    ({"M.hence": 'import "A.hence"\ncontract M extends B { }', "A.hence": "contract A { }"},
     "no  M.hence: line 2: unknown contract B"),
    ({"M.hence": '\nimport "A.hence"\ncontract M { }'}, "no  M.hence: line 2: no file A.hence"),
    # A line may read what no line before it changes: another entry, a field of the same record, or the state behind an open call.
    *(({"M.hence": "interface I { g(): UInt } contract M { endpoint E using I state e: E state x, y, z: UInt entity U(o: address) { n: UInt m: UInt } "
        "entity D(k: UInt) { v: UInt } external h() { x = 1 } " + body + " }"}, "ok  M.hence")
      for body in ("external f(n: UInt) { let after = x + n x = after y = after }", "external f(n: UInt) { x += n x -= 1 }",
                   "external f(n: UInt) { D(1).v = n D(2).v = D(3).v }", "external f(n: UInt) { if n > 1 { x += n } else { y = x } }",
                   "external f(n: UInt) { x += n let r = call e.g() during (h) y = r + x }", "external f(a: U, n: UInt) { a.n -= n a.m = a.m + 1 y = z }",
                   "invariant sum(U.n) == z external f(a: U, n: UInt) { a.n += n z = ? }")),
    # A message about two lines counts both of them in their files.
    ({"M.hence": 'import "A.hence"\ncontract M {\n state x: UInt\n external f() {\n x = 1\n x = 2 } }', "A.hence": "\n\n\ncontract A { }"},
     "no  M.hence: line 6: f changes x twice on one way, here and in line 5. All changes happen together at the end, so an assignment excludes any other change"),
    ({"M.hence": 'import "A.hence"\ncontract M extends A {\n external f() {\n t()\n require x < 5 } }', "A.hence": "contract A { state x: UInt\n transition t() {\n x = 1 } }"},
     "no  M.hence: line 5: this line reads x, but line 3 of A.hence has already changed x. All changes happen together at the end, so this would be the old value. "
     "Read it before that change, or name the new value, as in let after = x + n"),
    ({"M.hence": 'import "A.hence"\ncontract M extends A {\n external f() {\n t()\n x = 2 } }', "A.hence": "contract A { state x: UInt\n transition t() {\n x = 1 } }"},
     "no  M.hence: line 5: f changes x twice on one way, here and in line 3 of A.hence. All changes happen together at the end, so an assignment excludes any other change"),
    # The code of a contract contains the code of those that it creates.
    ({"M.hence": "contract M { external f() { let _ = create M() } }"}, "no  M.hence: line 1: unknown contract M. A contract can create only those that are declared before it or imported, "
     "so never itself, also not through others"),
    ({"M.hence": "contract A { external f() { let _ = create M() } }\ncontract M { external f() { let _ = create A() } }"},
     "no  M.hence: line 1: unknown contract M. A contract can create only those that are declared before it or imported, "
     "so never itself, also not through others"),
    ({"M.hence": "contract A { }\ncontract B { external f() { let _ = create A() } }\ncontract M { external f() { let _ = create B() } }"},
     "ok  M.hence"),
    ({"M.hence": 'import "A.hence"\ncontract M { }', "A.hence": '\nimport "M.hence"\ncontract A { }'},
     "no  A.hence: line 2: M.hence and this file import each other"),
    ({"M.hence": 'import "A.hence"\nimport "B.hence"\ncontract M { }', "A.hence": "contract X { }", "B.hence": "contract X { }"},
     "no  B.hence: line 1: contract X is declared twice"),
    ({"M.hence": 'contract M { }\nimport "A.hence"', "A.hence": "contract A { }"}, "no  M.hence: line 2: imports come first"),
    ({"M.hence": "\ufeffcontract M { }"}, "no  M.hence: line 1: the file begins with a byte order mark. Save it as UTF-8 without one"),
    ({"M.hence": 'import "A.hence"\ncontract M { }', "A.hence": "\ufeff// first\ncontract A { }"},
     "no  A.hence: line 1: the file begins with a byte order mark. Save it as UTF-8 without one"),
    # Every property stands in a file of its own, and this command is not the one for it.
    ({"M.hence": 'import "A.hence"\n\nproperty P of A { x <= 5 }', "A.hence": "contract A { state x: UInt }"},
     "no  M.hence: line 3: a property needs a file of its own that imports A. "
     "Use hence prove for that file, and hence build and hence explain for the file of the contract"),
]
HOLDING = "enum E { a, b } entity U(o: address) { x: UInt y: UInt[E] } state best: U state m: UInt "
RECORDS = "entity U(o: address) { x: UInt } entity P(i: UInt) { n: UInt } invariant "
# A body or a set of declarations, and a part of the expected message.
REJECTED = [
    ("external f() { require block.timestamp > 5 else its reason }", "`its reason` stands only behind a call"),
    ("external f() { send(caller, 1) else Lost(1) }", "unknown error Lost"),
    ("error Lost(UInt) external f() { send(caller, 1) else Lost() }", "Lost takes 1 argument, found 0"),
    ("external f() { send(caller, 1) else }", "expected a name"),
    # A name for a value has no limit, so its type cannot promise one, also if the value fits or nobody uses the name.
    # The same holds for a key. An invariant for `each p: P` would leave out the entries beyond the limit.
    ("entity P(id: uint8) { n: UInt }", "uint8 sets no limit here"),
    ("relation r(address, uint16) { n: UInt }", "uint16 sets no limit here"),
    ("external f() { let a: uint8 = 3 }", "uint8 sets no limit here"),
    ("enum Side { buy, sell } external f(n: UInt) { if n > 1 { each s in Side { let a: uint16[Side] = [n, n] } } }", "uint16 sets no limit here"),
    ("interface I { m(): UInt } endpoint P using I external f(p: P) { let a: uint8 = call p.m() }", "uint8 sets no limit here"),
    ("function g(n: uint8) = n", "uint8 sets no limit here"),
    ("transition g(n: uint8) { }", "uint8 sets no limit here"),
    ("curve root(a: uint8) = r { r^2 >= a }", "uint8 sets no limit here"),
    ("function g(n: uint256) = n", "uint256 sets no limit here"),
    # A name that nobody uses.
    ("state x: UInt external f(a: UInt, b: UInt) {\nlet left = a - b\nx = a }", "line 2: nobody uses left. Remove this line, or write a require if it is a condition"),
    ("transition t(n: UInt) { return (n, 2 * n) } state x: UInt external f(a: UInt) { let (b, c) = t(a) x = b }", "nobody uses c. Write _ in its place"),
    ("transition t(n: UInt) {\nlet b = n\nreturn 1 }", "line 2: nobody uses b. Remove this line"),
    ("interface I { g(): UInt } endpoint E using I external f(e: E) { let n = call e.g() }", "nobody uses n. Write _ in its place"),
    ("enum S { p, q } external f(n: UInt) { let xs = each i in S { return n } }", "nobody uses xs. Remove this line"),
    ("enum S { p, q } external f(n: UInt) { each i in S { let m = n + 1 } }", "nobody uses m. Remove this line"),
    ("external f(n: UInt) { let r = max ? { r * r <= n } }", "nobody uses r. Remove this line"),
    ("state x: UInt external f(n: UInt) { if n > 1 {\nlet m = n } else {\nlet m = 2 x = m } }", "line 2: nobody uses m. Remove this line"),
    ("function g(n: int8) = n", "no number has a sign, so there is no type int8"),
    ("function g(n: Unknown) = 1", "unknown type Unknown"),
    ("curve root(a: Unknown) = r { r^2 >= a }", "unknown type Unknown"),
    # The arguments of a function or curve have the kinds of its parameters.
    ("function g(a: bool) = a + 1\nexternal f() {\nlet x = g(3) }", "line 3: argument a of g: expected a condition, found a number"),
    ("function g(n: UInt) = n + 1\nexternal f() {\nlet x = g(true) }", "line 3: argument n of g: expected a number, found a condition"),
    ("function g(n: UInt) = n + 1 external f() = g(caller)", "argument n of g: expected a number, found address"),
    ("entity P(who: address) { n: UInt } function g(n: UInt) = n + 1 external f(p: P) = g(p)", "argument n of g: expected a number, found P"),
    ("entity P(who: address) { n: UInt } function g(p: P) = p.n external f() = g(caller)", "argument p of g: expected P, found address"),
    ("enum Side { buy, sell } function g(n: UInt[Side]) = n[buy] external f(n: UInt) = g(n)", "argument n of g: expected one value for each member of Side, found a single value"),
    ("external f(x: UInt[3], i: UInt) = x[i]", "the index of a list has to be written out"),
    ("external f(x: UInt[3]) = x[3]", "the index 3 is too large, the last one is 2"),
    ("enum Side { buy, sell } state s: Side external f(n: UInt) { s = n }", "expected a member of Side, found a number"),
    ("enum Side { buy, sell } state x: UInt[Side] external f() { x = [1, 2, 3] }", "expected one value for each member of Side, found a list of 3 values"),
    ("state h: bytes32 external f() { h = bytes32(5) }", "bytes32(…) takes a text in quotes. Other bytes are written as 0x with 64 hexadecimal digits"),
    ("state h: bytes32 external f() { h = 0x"+"1f"*31+" }", "A bytes32 is written as 0x with 64 hexadecimal digits"),
    ("state h: bytes32 external f() { h = 0x"+"1f"*33+" }", "A bytes32 is written as 0x with 64 hexadecimal digits"),
    ("state h: bytes32 external f() { h = 0x"+"1f"*32+" + 1 }", "+ needs numbers"),
    ("state n: uint256 external f() { n = 0x"+"1f"*32+" }", "expected a number, found bytes32"),
    ("external f(h: bytes32) { require h < 0x"+"1f"*32+" }", "only numbers are ordered"),
    # The same key, once by its name and once as it is.
    ("const ROLE = 0x"+"1f"*32+" entity R(id: bytes32) { n: UInt } external f() { R(ROLE).n = 1 R(0x"+"1f"*32+").n = 2 }", "changes R.n for the same key twice"),
    ("external f(x: String[8][2]) { }", "there are no lists of lists and no lists of texts"),
    ("external f(x: string) { }", "a text has a greatest length"),
    ("state s: UInt invariant root(true) <= s curve root(a: UInt) = r { r^2 >= a }", "argument a of root: expected a number, found a condition"),
    # The search for a number is a statement of its own.
    ("external f(a: UInt) { let b = 1 + max ? { b * b <= a } }", "such as let x = max ? { … }, and the expression then uses x"),
    ("external f(a: UInt) { require (min ? { true }) > a }", "such as let x = max ? { … }, and the expression then uses x"),
    ("external f(a: UInt) { let b = a * ? }", "such as let x = max ? { … }, and the expression then uses x"),
    ("external f(a: UInt) { if a > 1 { let b = a } else { let c = a } return b }", "b was declared inside of a branch or a loop and ended with it"),
    ("external f(a: UInt) { if a > 1 { if a > 2 { let b = a } } return b }", "b was declared inside of a branch or a loop and ended with it"),
    ("enum E { x, y } external f(a: UInt) { each i in E { let b = a } return b }", "b was declared inside of a branch or a loop and ended with it"),
    ("external f(a: UInt) { if a > 1 { let b = a } return c }", "unknown name c"),
    # These words can follow a complete statement, so `receive 5 of t from (x)` would have two readings.
    ("state n: UInt transition from(x: UInt) { n = x }", "from cannot name a transition"),
    ("state n: UInt transition to(x: UInt) { n = x }", "to cannot name a transition"),
    ("state n: UInt transition value(x: UInt) { n = x }", "value cannot name a transition"),
    ("state n: UInt transition of(x: UInt) { n = x }", "of cannot name a transition"),
    # Only the division outside is exact.
    ("state a, b, c: UInt invariant nondecreasing(a / b * c)", "a division inside of it rounds"),
    ("state a, b, c: UInt invariant nondecreasing(a / b / c)", "a division inside of it rounds"),
    ("state a, b, c: UInt invariant nondecreasing((a + b / 2) / c)", "a division inside of it rounds"),
    ("state a, b, c: UInt invariant nondecreasing(a / (b / c))", "a division inside of it rounds"),
    ("state a, b: UInt function price() = a / b invariant nondecreasing(price())", "a division inside of it rounds"),
    ("state a, b: UInt function price() = a / b function twice() = 2 * price() invariant nondecreasing(twice() / b)",
     "a division inside of it rounds"),
    ("state a, b: UInt function sum(x: UInt) = x + 1 invariant sum(a) == b", "sum has its own meaning"),
    ("relation nondecreasing(address): UInt", "nondecreasing has its own meaning"),
    ("relation r(address): { x: UInt }", "expected a name"),
    ("entity P(id: bytes32) { x: UInt } event E(UInt) external f(p: P) { emit E(p) }", "expected a number, found P"),
    ("entity P(id: UInt) { x: UInt } event E(address) external f(p: P) { emit E(p) }", "expected address, found P"),
    ("entity P(id: UInt) { x: UInt } entity Q(id: UInt) { x: UInt } transition g(q: Q) { q.x = 1 } external f(p: P) { g(p) }", "expected Q, found P"),
    ("relation r(address): UInt state n: UInt invariant sum(r) == == n", "expected an expression"),
    ("state a, b, c: UInt invariant a < b < c", "comparisons cannot be chained"),
    # A record is ordered against a number only if a number is its key. Two records are names and no quantities.
    *((f"entity D(id: UInt) {{ n: UInt }} entity H(owner: address) {{ n: UInt }} enum K {{ low, high }} state count: UInt external f(d: D, e: D, h: H, k: K) {{ require {test} }}", said)
      for test, said in [("d < e", "only numbers are ordered"), ("k < 1", "only numbers are ordered"), ("1 > k", "only numbers are ordered"),
                         ("h < count", "cannot be compared"), ("count > h", "cannot be compared"), ("d + 1 > count", "needs numbers")]),
    ("state a, b: UInt invariant -a <= b", "expected an expression"),
    ("state x: UInt external f() { x = 1 x = y }", "unknown name y"),
    # Two changes that certainly meet.
    ("state x: UInt external f() {\nx = 1\nx = 1 }",
     "line 3: f changes x twice on one way, here and in line 2"),
    ("state x: UInt external f(n: UInt) {\nx = 1\nif n > 5 {\nx += 1 } }",
     "line 4: f changes x twice on one way, here and in line 2"),
    ("state x: UInt external f(n: UInt) {\nif n > 5 {\nx += 1 }\nx = 1 }",
     "line 4: f changes x twice on one way, here and in line 3"),
    ("state x: UInt external f(n: UInt) {\nif n > 5 {\nx = 1 } else {\nx = 2 }\nif n > 9 {\nx = 3 } }",
     "line 6: f changes x twice on one way, here and in line 3"),
    ("state x: UInt external f(n: UInt) {\nif n > 5 { return 1 } else {\nx = 2 }\nif n < 2 {\nx = 3 }\nreturn 2 }",
     "line 5: f changes x twice on one way, here and in line 3"),
    ("entity Box(owner: address) { m: UInt } external f() {\nlet mine = Box(caller)\nmine.m = 1\nBox(caller).m = 2 }",
     "line 4: f changes Box.m for the same key twice on one way, here and in line 3"),
    ("enum Side { buy, sell } state x: UInt[Side] state y: UInt external f() {\neach s in Side {\ny = 1 } }",
     "line 3: this line changes y twice on one way through f"),
    ("enum Side { buy, sell } state x: UInt[Side] external f() {\nx[buy] = 1\neach s in Side {\nx[s] += 1 } }",
     "line 4: f changes x for the same key twice on one way, here and in line 2"),
    ("state x: UInt transition g(n: UInt) {\nx = n }\nexternal f() {\ng(1)\ng(2) }",
     "line 2: this line changes x twice on one way through f"),
    ("state x: UInt constructor() {\nx = 1\nx = 2 }",
     "line 3: constructor changes x twice on one way, here and in line 2"),
    ("state a, b: UInt invariant a == b external f() {\na = ?\na = 1 b = 1 }",
     "line 3: f changes a twice on one way, here and in line 2"),
    # A line that would read the old value of a field that a line before it has changed.
    *((f"state x, y: UInt event V(UInt) external f(n: UInt) {{\n{change}\n{line} }}",
       "line 3: this line reads x, but line 2 has already changed x. All changes happen together at the end, so this would be the old value")
      for change in ("x += n", "x = 1", "if n > 1 { x -= n }", "if n > 1 { y = 1 } else { x = n }")
      for line in ("require x <= 5", "let z = x", "emit V(x)", "x -= x", "send(caller, x)", "if x > 5 { emit V(1) }")),
    ("state x: UInt external f(n: UInt) {\nx += n\nreturn x }", "the return of f reads x, but line 2 has already changed x"),
    ("state x: UInt external f(n: UInt) { x += n require x <= 5 }", "line 1: this line reads x, but it has already changed x."),
    ("state x: UInt function twice() = x * 2 external f(n: UInt) {\nx += n\nrequire twice() <= 5 }",
     "line 3: this line reads x, but line 2 has already changed x."),
    ("state x, y: UInt transition t(n: UInt) {\nx += n }\nexternal f(n: UInt) {\ny = n\nt(n)\nrequire x <= 5 }",
     "line 6: this line reads x, but line 2 has already changed x."),
    ("state x: UInt transition t() {\nrequire x < 5\nx += 1 }\nexternal f() {\nt()\nt() }",
     "line 2: this line reads x, but line 3 has already changed x."),
    ("enum E { a, b } state x: UInt state y: UInt[E] external f(n: UInt) {\neach e in E {\ny[e] = x\nx += n } }",
     "line 3: this line reads x, but line 4 has already changed x."),
    ("entity U(o: address) { n: UInt } external f(a: U, b: U, k: UInt) {\nrequire a != b\na.n -= k\nb.n = b.n + k }",
     "line 4: this line reads U.n, but line 3 has already changed U.n for a key that can be the same."),
    ("entity U(o: address) { n: UInt } state best: U state x: UInt external f(k: U) {\nbest = k\nx = U(best).n }",
     "line 3: this line reads best, but line 2 has already changed best."),
    ("state x: UInt invariant x <= now", "an invariant depends only on the fields of the contract, and now is not one of them"),
    *((f"state x, y: UInt entity T(id: UInt) {{ n: UInt }} state o: address constructor(a: address) {{ o = a }} {line}", said) for line, said in [
        *((f"invariant {rule}", "has the form amount <= self.balance") for rule in (
            "x == self.balance", "x < self.balance", "self.balance <= x", "x + self.balance <= y", "x <= self.balance - y", "x <= self.balance || y == 0",
            "if y == 0 then x <= self.balance else x == 0", "nondecreasing((self.balance + 1) / (x + 1))", "sum(T.n) == self.balance", "self.balance <= self.balance")),
        ("invariant each t: T, t.n <= self.balance", "so this line has no each. Write the sum"),
        ("invariant x <= self.balance invariant y <= self.balance", "a second invariant about self.balance"),
        ("invariant x + sum(T.n) <= self.balance", "a sum over records stands in an invariant, alone"),
        *((f"receive() {{ }} invariant x + {name} <= self.balance", f"depends only on the fields of the contract, and {name} is not one of them") for name in ("now", "paid")),
        ("function f(n) = n <= self.balance invariant f(x)", "has the form amount <= self.balance"),
        ("upgradeable by o invariant x <= self.balance", "does not go together with upgrades yet")]),
    ("entity P(id: UInt) { to: address n: UInt } abi { view all = P }", "P is a whole record and not a value. Name one of its fields, such as P."),
    ("entity P(id: UInt) { to: address n: UInt } external f(i: UInt) = P(i).n + P", "P is a whole record and not a value"),
    ("external f(xs: UInt[]) { }", "a list has a fixed length, such as UInt[3]"),
    ("external f(data: bytes) { }", "data of any length cannot be passed on yet, so there is no type bytes"),
    ("state x: bytes32 external f(n: UInt) { require hash(n) == x }", "the language has no hash function yet"),
    ("state x: UInt external f() { paid = 1 }", "expected a name, found paid"),
    ("state x: UInt external f() { total += 1 }", "unknown name total"),
    ("state x: UInt external f(n: UInt) { let m = n m = 5 }", "m names a value that never changes"),
    ("external f() = 1.5", "there are no fractions"),
    ("/* text */ external f() = 1", "a comment begins with // and ends with its line"),
    ("state x: UInt external f(n: UInt) { x = n; }", "nothing stands at the end of a line, so leave out the ;"),
    ("state x: UInt; external f() = x", "nothing stands at the end of a line, so leave out the ;"),
    ("external f(n: UInt) returns (UInt) { return n }", "the type of a result stands behind a colon, as in f(n: UInt): UInt"),
    ("external f(n: UInt) { require n > 0, \"too small\" }", "the reason stands behind else, as in require n > 0 else \"too small\""),
    ("state x: UInt external f() { x++ }", "a field changes with +=, -= or =, as in x += 1"),
    ("state x: UInt external f() { x *= 2 }", "a field changes with +=, -= or =, as in x = x * 2"),
    ("state x: UInt external f() { for i in 1..5 { x += 1 } }", "the language has no loop with a counter"),
    ("state x: UInt external f() { while x < 5 { x += 1 } }", "the language has no loop with a counter"),
    ("state x: UInt function f(n: UInt) { x = n }", "a function is one formula behind =. A transition holds statements"),
    ("entity E(a: address) { n: UInt } external f(a: address) = E[a].n", "a key stands in parentheses, as in E(…)"),
    ("relation b(address): UInt external f(a: address) { b[a] = 1 }", "a key stands in parentheses, as in b(…)"),
    ("external f() { require 1 > 0 else \"few\n }", "the closing quote of a text is missing"),
    ("function g(n) = n external f() = g(1, 2)", "g takes 1 argument, found 2"),
    ("entity U(a: address) { x: UInt, y: UInt }", "no comma stands behind the type of a field"),
    ("relation r(address): UInt invariant each k: r, k <= 5", "r is a relation. Name its keys instead"),
    *(("entity P(i: UInt) { n: UInt } relation r(P, address): UInt relation s(address, address): UInt invariant " + law, said) for law, said in [
        ("each a: address, p: P, r(p, a) <= 5", "the names behind each stand in another order, or with other types, than the keys of r"),
        ("each a: address, b: bytes32, s(b, a) <= 5", "expected address, found bytes32"),
        ("each a: address, b: address, s(a, a) <= 5", "a rule about two records cannot be written yet"),
        ("each a: address, a: address, s(a, a) <= 5", "a is already defined"),
        ("each p: P, a: address, p.n <= 5", "a rule about two records cannot be written yet"),
        ("each a: address, b: address, s(a, b)", "expected a condition")]),
    ("state x: address[3] abi { view x }", "x is a list of 3 values"),
    ("interface I { view p(): UInt } endpoint E using I external view g() = 1 external view f(e: E) { let p = call e.p() during (g) return p }", "a view needs no during"),
    ("external f() { send(caller, 1) during (g) }", "there is no external method g that could stay open during the call"),
    ("external f() { send(caller, 1) during (receive) }", "there is no external method receive that could stay open during the call"),
    ("external f() { send(caller, 1) during any, f }", "expected a name"),
    ("interface I { view p(): UInt } endpoint E using I external view f(e: E) { let p = call e.p() during any return p }", "a view needs no during"),
    ("external f() { send(caller, 1) else \"no\" during (f) }", "expected a name, found during"),
    ("receive() { } receive any() { }", "second receive"),
    ("receive any(n: UInt) { }", "expected )"),
    ("receive every() { }", "expected ("),
    ("state x: UInt external f() { now = 1 }", "expected a name, found now"),
    ("external f(caller: address) { require caller != zero }", "expected a name, found caller"),
    ("state paid: UInt", "expected a name, found paid"),
    ("entity U(o: address) { paid: UInt }", "expected a name, found paid"),
    ("state n: UInt external f() { n += paid } receive() { }", "f accepts no ether, so paid is always 0 in it"),
    ("state n: UInt transition put() { n += paid } external payable g() { put() } external f() { put() }", "f accepts no ether, so paid is always 0"),
    ("function worth() = 2 * paid external view f() = worth()", "f accepts no ether, so paid is always 0"),
    ("state n: UInt constructor() { n = paid }", "the constructor accepts no ether"),
    ("transition mine() { return caller == zero } external f() { mine() n = 1 }",
     "nobody uses the result of mine. Write require mine(…), or let _ = mine(…)"),
    ("transition two() { return (1, 2) } external f() { two() }", "nobody uses the result of two. Give it a name with let"),
    ("transition two() { return (1, 2) } external f() { let (_, b, _) = two() n = b }", "3 names for 2 values"),
    ("state n: UInt transition one() { return 1 } external f() { let _ = one() n = _ }", "unknown name _"),
    ("state n: UInt external f() { let _ = n + 1 }", "this statement has no effect"),
    ("external f() { let _ = min ? { 2 * n >= 1 } }", "a chosen number needs a name"),
    ("state _: UInt", "_ stands for a result that nobody needs"),
    ("state n: UInt external f() { n = 1 / 10 * n }", "1 / 10 is 0, because a quotient is rounded down. Multiply first: n / 10"),
    ("state n: UInt const FEE = 3 const SCALE = 10^4 external f(a: UInt) { n = (a + 1) * (FEE / SCALE) }", "3 / 10000 is 0, because a quotient is rounded down. Multiply first: x * 3 / 10000"),
    ("const TENTH = 1 / 10", "1 / 10 is 0"),
    ("enum Side { a, b } external f() { let r: bool[Side] = each k in Side { return 1 } }", "expected a condition, found a number"),
    ("enum Side { a, b } external f() { let r: UInt = each k in Side { return 1 } }", "expected a single value"),
    ("state uint8: UInt", "uint8 is a type, choose another name"),
    ("external f(address: UInt) { }", "address is a type, choose another name"),
    ("state n: UInt external f() { n() = 1 }", "n is a field and has no keys, so write n without parentheses"),
    ("state n: UInt external f() { n = 1 } invariant n() <= 9", "n is a field and has no keys"),
    ("state n: UInt external view f() = n()", "n is a field and has no keys"),
    ("state x: UInt curve c(a) = k { let b = a * 2 k <= a } external f(n: UInt) { require c(1) >= n x = n }", "c does not use b, so leave this let out"),
    ("relation r(address[31]): UInt external f(a: address) { r(a) = 1 }", "a key is one value, and address[31] is a list"),
    ("entity U(a: address[2]) { x: UInt } external f(a: address) { U(a).x = 1 }", "a key is one value, and address[2] is a list"),
    ("enum E { p, q } relation r(address, uint256[E]): UInt external f(a: address) { r(a, 1) = 1 }", "a key is one value, and uint256[E] is a list"),
    ("external f(a: UInt[0xAbAbAbAbAbAbAbAbAbAbAbAbAbAbAbAbAbAbAbAb]) { }", "a list or a text has a length from 1 to 65536"),
    ("external f(a: UInt[0]) { }", "a list or a text has a length from 1 to 65536, and not 0"),
    ("state x: String[1000000000]", "a list or a text has a length from 1 to 65536, and not 1000000000"),
    ("relation r(): UInt external f() { r() = 1 }", "a relation has a key. Without one it is a field, such as state r: UInt"),
    ("entity Deal(id: String[8]) { price: UInt }", "a text cannot be a key"),
    ("external payable f(paid: UInt) { }", "expected a name, found paid"),
    ("external g(n: UInt) { let paid = n return paid }", "expected a name, found paid"),
    ("function f(paid) = paid", "expected a name, found paid"),
    ("external g(n: UInt) { let s = sum paid in Side { n } } enum Side { a, b }", "expected a name, found paid"),
    ("state x: address external f() { x = msg.sender }", "write caller in place of msg.sender"),
    ("state x: UInt external payable f() { x = msg.value }", "write paid in place of msg.value"),
    ("state x: UInt external f() { x = block.timestamp }", "write now in place of block.timestamp"),
    ("state x: Nat", "there is no type Nat. Write UInt"),
    ("curve root(a) = r { r^2 == a }", "the curve root needs a condition with >= or <="),
    ("curve root(a) = r { r^2 }", "the curve root needs a condition with >= or <="),
    ("entity U(a: address) { x: UInt } state n: UInt invariant sum(U.x) = n", "a condition compares two values with =="),
    *[("entity T(id: uint256) { owner: address n: UInt } entity O(who: address) { c: UInt } relation r(T, uint256): UInt relation q(uint256, uint256): UInt enum E { a, b } state n: UInt "
       "invariant " + rule, text) for rule, text in [
        ("sum t in T { t.n } <= n", "alone on one side of =="), ("sum t in T { t.n } + 1 == n", "alone on one side of =="),
        ("sum t in T { t.n } == sum(O.c)", "alone on one side of =="), ("each e in E { sum t in T { t.n } <= n }", "alone on one side of =="),
        ("each o: O, sum t in T { if t.owner == o then 1 else 0 } == o.c", "every t that nobody has written to would count"),
        ("sum t in T { 100 / t.n } == n", "for a t that nobody has written to this has no value"),
        ("sum t in T { t.n * (100 / t.n) } == n", "for a t that nobody has written to this has no value"),
        ("sum t in T { t.n * (t.n - 1) } == n", "for a t that nobody has written to this has no value"),
        ("each t: T, sum k in uint256 { r(t, k) * (10 / k) } == n", "with 0 for every key this has no value"),
        ("each t: T, sum k in uint256 { r(t, k) * (k - 1) } == n", "with 0 for every key this has no value"),
        ("each t: T, sum k in uint256 { r(t, k) * (if k < 5 then 7 % k else 1) } == n", "with 0 for every key this has no value"),
        ("each t: T, sum k in uint256 { r(t, k) * (k / 0) } == n", "for a k that nobody has written to this has no value"),
        ("each t: T, sum k in uint256 { if t < 3 then 1 else r(t, k) } == n", "every k that nobody has written to would count"),
        ("sum t in T { 1 } == n", "every t that nobody has written to would count"), ("sum t in T { t.n + 1 } == n", "every t that nobody has written to would count"),
        ("each o: O, sum t in T { t.n * o.c } == n", "O.c is the same for every t"), ("sum t in T { sum k in uint256 { r(t, k) * t.n } } == n", "T.n is the same for every k"),
        ("sum k in uint8 { q(k, k) } == n", "q has keys of another type than k"), ("sum k in uint256 { q(k + 1, k) } == n", "q is read at a key that is computed from k"),
        ("sum t in T { t.owner } == n", "expected a number"), ("sum t in T { t.n * now } == n", "now is not one of them"), ("sum t in S { t.n } == n", "unknown type S"),
        ("sum n in T { n.n } == n", "n is already defined")]],
    ("event Paid(indexed address)", "the abi section says which values an event indexes"),
    ("external f(a, b: UInt) { }", "the parameter a needs a type"),
    ("transition t(a) { } external f() { t(1) }", "the parameter a needs a type"),
    ("interface I { f() } entity U(a: address) using I { x: UInt }", "an entity has no interface"),
    # A field that holds a record. The form in the message is one of SAME.
    *((HOLDING + text, said) for text, said in [
        ("external f(n: UInt) { best.x += n }", "the field best holds a record of U, so write U(best).x"),
        ("external f() = best.x + 1", "the field best holds a record of U, so write U(best).x"),
        ("external f() { best.y[b] = 1 }", "the field best holds a record of U, so write U(best).y"),
        ("external f() { best.z = 1 }", "only state can be assigned"), ("external f() = best.z", "unknown field z"), ("external f() { m.x = 1 }", "only state can be assigned")]),
    *((RECORDS + law, "a rule about two records cannot be written yet, only one about the entries of a table with the keys u, ") for law in
      ["each u: U, v: U, u.x <= v.x", "each u: U, p: P, u.x <= p.n"]),
    ("enum E { u, v } entity U(o: address) { x: UInt } invariant each u: U, u.x <= 5", "u is already defined"),
    ("entity U(o: address) { x: UInt } state top: UInt invariant each top: U, top.x <= 5", "top is already defined"),
    (RECORDS + "each u: U, each v: U, u.x <= v.x", "one each covers all names, as in each a: A, b: B, …"),
    ("state x: UInt external f(n: UInt) { x = max(x, n) }", "there is no function max. Write if a > b then a else b"),
    ("external f(n: UInt) = 1 + min(n, 5)", "there is no function min. Write if a < b then a else b"),
    ("external f() = address(0)", "0x with 40 hexadecimal digits is an address, self is this contract and zero the empty address"),
    ("state x: UInt external f() { receive 1 of x }", "expected an endpoint"),
    ("state x: UInt external f() { pay 1 }", "expected of"),
    ("abi { view n }", "unknown name n"),
    ("interface I { ping(): bool } endpoint P using I assumed X", "there is no assumption X of I"),
    ("interface I { ping(): bool } interface J { ping(): bool } assumption X of J { ping() } endpoint P using I assumed X",
     "there is no assumption X of I"),
    # Nothing is known about the code of the caller, so the choice is only an address.
    ("interface I { ping(): bool } endpoint P using I certified X state p: P external f(n: UInt) { let q = if n > 5 then p else caller require call q.ping() }",
     "expected an endpoint"),
    ("interface I { ping(): bool } endpoint P using I certified X state p: P external f(n: UInt) { let q = if n > 5 then caller else p require call q.ping() }",
     "expected an endpoint"),
    ("external f(n: UInt) { let q = if n > 5 then caller else n }", "the two branches have different types"),
    ("assumption X of I { ping() }", "unknown interface I"),
    ("interface I { ping(): bool } assumption X of I { ping() } assumption X of I { !ping() }", "assumption X is declared twice"),
    ("external f(n: UInt) { require n == 0x70997970c51812dc3a010c7d01b50e0d17dc79c8 }", "cannot be compared"),
    ("external f(n: UInt) { require caller == 0x70997970c51812dc3a010c7d01b50e0d17dc79 }", "cannot be compared"),
    ("const rate = 0x70997970c51812dc3a010c7d01b50e0d17dc79c8 external f(n: UInt) = n * rate", "needs numbers"),
    ("interface I { ping(): bool? }", "expected"),
    ("event E() abi { view E }", "unknown name E"),
    ("state n: UInt external n() = 1 abi { view n }", "method n() is declared twice"),
    ("state x: UInt external view f() { x = 1 return x }", "a view cannot change anything"),
    ("state x: UInt external f(x: UInt) { }", "x is already defined"),
    ("state x: address external f() { x += 1 }", "expected"),
    ("external f(a: UInt) { let b = min ? { c >= a } }", "unknown name c"),
    ("state x: UInt invariant x <= paid", "and paid is not one of them"),
    ("external f() { return 1 return 2 }", "nothing can follow return"),
    ("external f(a: UInt) { if a > 0 { return 1 } return zero }", "different return types"),
    ("external f(a: UInt) = a external f(b: UInt) = b", "declared twice"),
    ("interface I { ping(): bool } endpoint P using I certified X external f(p: P) { require call p.ping() }",
     "cannot supply a certified P"),
    ("interface I { ping(): bool } endpoint P using I certified X external f(a: address) { let p = P(a) }",
     "not a certified P"),
    ("interface I { ping(): bool } endpoint P using I external view f(p: P) { let x = call p.ping() return x }",
     "a view cannot call ping"),
    ("enum E { a, b } state x: UInt[E] external f() { x[2] = 1 }", "the index 2 is too large"),
    ("external f(a: UInt) { require a < 1 < 2 }", "cannot be chained"),
    ("guard transient", "closed to reentry by default"),
    ("state x: UInt external f() { invariant x > 1 x = 2 }", "an invariant is a promise of the contract"),
    ("function f(a) = a function f(b) = b", "line 1: name f is declared twice"),
    ("state x: UInt function x() = 1", "name x is declared twice"),
    ("event E(UInt) event E(address)", "event E is declared twice"),
    ("enum E { a } state x: UInt[E] invariant each k in E { x[k] + paid > 0 }", "and paid is not one of them"),
    ("external f() {", "line 1: "),
    ("state x: UInt external f(n: UInt) { if n == 0 { return 1 } x = n }", "does not return a value on every path"),
    ("transition g(n: UInt) { if n == 0 { return 5 } } external view f(n: UInt) { let y = g(n) return y }",
     "does not return a value on every path"),
    ("enum E { a, b } external view f(n: UInt) { let xs = each k in E { if n == 0 { return 1 } return 2 } return xs[a] }",
     "returns only at its end"),
    ("state x: UInt external f() { g() } transition g() { x = 1 }", "declared before it is used"),
    ("entity U(o: address) { n: UInt } transition g(u: U) { u.n = 1 } external f(a: address) { g(a) }",
     "expected U, found address"),
    # A viewer may show the end of these comments as a line of its own, or in another order.
    *((f"external f(n: UInt) {{ // at most ten{c} require n <= 10\n}}", "can hide where it ends")
      for c in "\r\v\f\x85\u2028\u2029\u200f\u202e\u2066"),
]
# Two ways to write the same specification.
TOKEN = "interface T { transfer(to: address, n: UInt): bool transferFrom(o: address, to: address, n: UInt): bool } "
HOLDER = "endpoint E using T state t: E state n: UInt "
PAYING = "external f(o: address) {{ receive 5 of t {} pay 5 of t {} }}"
# Two changes of one field that may meet or not. The proof decides, so the parser takes them.
APART = [
    "state x: UInt external f(n: UInt) { if n > 5 { x = 1 } else { x = 2 } }",
    "state x: UInt external f(n: UInt) { if n > 5 { x = 1 } if n < 2 { x = 2 } }",
    "state x: UInt external f(n: UInt) { if n > 5 { x = 1 return 1 } else { require n > 1 } x = 2 return 2 }",
    "state x: UInt external f(n: UInt) { x += n x -= 1 x += 2 }",
    "entity Box(owner: address) { m, l: UInt } external f(who: address) { require who != caller Box(who).m = 1 Box(caller).m = 2 Box(who).l = 3 }",
    "enum Side { buy, sell } state x: UInt[Side] external f(k: Side) { x[k] = 1 each s in Side { if s != k { x[s] = 0 } } }",
    "state x: UInt transition g(n: UInt) { if n > 5 { x = n return 1 } return 2 } external f(n: UInt) { let m = g(n) if m == 2 { x = 9 } }",
    # A call with `during` stores the changes made so far, and the next ones count from there.
    "state x: UInt state peer: P external g() { } external f() { x = 1 call peer.hello() during (g) x = 2 }",
    "state x: UInt external g() { } external f() { x = 1 send(caller, 1) during (g) x = 2 }",
    "state x: UInt state peer: P relation r(UInt): UInt external g() { } external f() { r(x) = 1 x = 5 call peer.hello() during (g) r(x) = 2 }",
]

SAME = [
    # One member of a family is enough, and so is one round of a loop.
    ("contract C { enum S { p, q } state x: UInt external f(n: UInt) { let xs = each i in S { return n } x = xs[q] } }",
     "contract C { enum S { p, q } state x: UInt external f(n: UInt) { let xs: UInt[S] = each i in S { return n } x = xs[q] } }"),
    ("contract C { entity U(a: address) { x: UInt } state n: UInt invariant sum(U.x) == n external f() { n = n } }",
     "contract C { entity U(a: address) { x: UInt } state n: UInt invariant sum u in U { u.x } == n external f() { n = n } }"),
    ("contract C { entity U(a: address) { x: UInt } state n: UInt invariant sum(U.x) == n external f() { n = n } }",
     "contract C { entity U(a: address) { x: UInt } state n: UInt invariant n == sum(U.x) external f() { n = n } }"),
    ("contract C { entity P(id: uint256) { x: UInt } relation r(P, address): UInt state n: UInt invariant sum(r) == n external f() { n = n } }",
     "contract C { entity P(id: uint256) { x: UInt } relation r(P, address): UInt state n: UInt invariant sum p in P { sum a in address { r(p, a) } } == n external f() { n = n } }"),
    ("contract C { enum E { a, b } state x: UInt[E] invariant each k in E { x[k] <= 5 } }",
     "contract C { enum E { a, b } state x: UInt[E] invariant x[a] <= 5 invariant x[b] <= 5 }"),
    # A record with a number as its key can stand on either side of a comparison with a number.
    *((f"contract C {{ entity D(id: {key}) {{ n: UInt }} state count: uint256 invariant each d: D, {one} || d.n == 0 external f(d: D, m: UInt) {{ require {two} }} }}",
       f"contract C {{ entity D(id: {key}) {{ n: UInt }} state count: uint256 invariant each d: D, {other} || d.n == 0 external f(d: D, m: UInt) {{ require {last} }} }}")
      for key in ("UInt", "uint256") for one, other, two, last in [("d < count", "count > d", "d >= m", "m <= d"), ("d <= count", "count >= d", "d > m", "m < d")]),
    # A field that holds a record works like one that holds its key.
    ("contract C { entity U(o: address) { x: UInt } state best: U external f(u: U, n: UInt) { let old = U(best).x U(best).x += n best = u return old } }",
     "contract C { entity U(o: address) { x: UInt } state best: address external f(u: U, n: UInt) { let old = U(best).x U(best).x += n best = u return old } }"),
    # Interfaces outside of the contracts belong to all of them.
    (TOKEN + "contract C { " + HOLDER + "}", "contract C { " + TOKEN + HOLDER + "}"),
    # Parentheses change nothing if one name stands in them.
    (TOKEN + "contract C { " + HOLDER + PAYING.format("from (o)", "to (o)") + " }", TOKEN + "contract C { " + HOLDER + PAYING.format("from o", "to o") + " }"),
    # A field can have the name of a word that follows a call.
    ("interface I { go() } contract C { endpoint P using I state p: P state value: UInt external f() { call p.go() value = 3 } }",
     "interface I { go() } contract C { endpoint P using I state p: P state value: UInt external f() { call p.go() during () value = 3 } }"),
    # A negation binds tighter than every operator, wherever it stands.
    *(("contract C { state a, b, c: bool state n: UInt invariant " + short + " }",
       "contract C { state a, b, c: bool state n: UInt invariant " + full + " }") for short, full in [
        ("!a || b", "(!a) || b"), ("!a && b || c", "((!a) && b) || c"), ("a || !b && c", "a || ((!b) && c)"),
        ("a && !b == c", "a && ((!b) == c)"), ("!!a || b", "(!(!a)) || b"), ("!(a || b) && c", "(!(a || b)) && c"),
        ("n + 1 == 2 && !b || c", "((n + 1 == 2) && (!b)) || c"), ("(if a then !b else !c) || a", "(if a then (!b) else (!c)) || a")]),
    # A choice between two texts has room for both.
    ('contract C { external view f(a: bool) = if a then "yes" else "no, not at all" }',
     'contract C { external view f(a: bool): String[14] = if a then "yes" else "no, not at all" }'),
    # Forty hexadecimal digits are an address, other lengths are a number.
    ("contract C { entity U(o: address) { x: UInt } const a = 0x70997970C51812dc3A010C7d01b50e0d17dc79C8 const n = 0x10 external f() { U(a).x = n } }",
     "contract C { entity U(o: address) { x: UInt } external f() { U(0x70997970c51812dc3a010c7d01b50e0d17dc79c8).x = 16 } }"),
    # With 64 digits it is a bytes32.
    ("contract C { const u = 0x5553440000000000000000000000000000000000000000000000000000000000 state h: bytes32 external f(c: bool) { require u != h h = if c then h else u } external g() = u }",
     "contract C { state h: bytes32 external f(c: bool) { require bytes32(\"USD\") != h h = if c then h else bytes32(\"USD\") } "
     "external g() = bytes32(\"USD\") }"),
    # Comments may use tabs, other alphabets and the line breaks of Windows.
    ("contract C { external f(n: UInt) { // \tне больше 10 → n\r\n require n <= 10 } }",
     "contract C { external f(n: UInt) {\n require n <= 10 } }"),
    # The three words stay free for other names, which come first.
    ("contract C { state last: UInt external f() { last = 3 } external g() = last }",
     "contract C { state last: UInt external f() { last = 3 } external view g() = last }"),
    ("contract C { " + TOKEN + HOLDER + "external f(x: UInt, a: address) { receive 2 * x of t pay x of t receive x of t from a pay x of t to a } }",
     "contract C { " + TOKEN + HOLDER + "external f(x: UInt, a: address) { require call t.transferFrom(caller, self, 2 * x) "
     "require call t.transfer(caller, x) require call t.transferFrom(a, self, x) require call t.transfer(a, x) } }"),
    ("contract C { transition pay(x: UInt) { n = x } state n: UInt external f() { pay(1) } }",
     "contract C { transition pay(x: UInt) { n = x } state n: UInt external f() { pay(1) } }"),
    # `to` and `from` stay names of parameters.
    ("contract C { " + TOKEN + HOLDER + "entity U(o: address) { x: UInt } external f(to: U, from: U, x: UInt) { pay x of t to.x += x receive x of t from.x -= x pay x of t to from } }",
     "contract C { " + TOKEN + HOLDER + "entity U(o: address) { x: UInt } external f(to: U, from: U, x: UInt) { require call t.transfer(caller, x) to.x += x "
     "require call t.transferFrom(caller, self, x) from.x -= x require call t.transfer(from, x) } }"),
    # Public values. The keys of a table become parameters.
    ("contract C { enum E { a, b } entity U(o: address) { x: UInt y: UInt[E] } relation r(U, UInt): UInt state n: UInt state z: UInt[E] "
     "function two() = 2 * n abi { view n, size = n, z, x = U.x, y = U.y, r, twice = two(), one = 1, first = z[a] } }",
     "contract C { enum E { a, b } entity U(o: address) { x: UInt y: UInt[E] } relation r(U, UInt): UInt state n: UInt state z: UInt[E] "
     "function two() = 2 * n external view n() = n external view size() = n external view z(_1: E) = z[_1] external view x(_1: U) = _1.x "
     "external view y(_1: U, _2: E) = _1.y[_2] external view r(_1: U, _2: UInt) = r(_1, _2) external view twice() = 2 * n "
     "external view one() = 1 external view first() = z[a] }"),
    ("contract C { relation r(address): UInt abi { view r r(address): uint8 } }",
     "contract C { relation r(address): UInt external view r(_1: address) = r(_1) abi { r(address): uint8 } }"),
    # A record stands for its key, whatever the type of the key.
    ("contract C { entity P(id: UInt) { x: UInt } event E(UInt) state last: UInt external f(p: P) { last = p emit E(p) return p } }",
     "contract C { entity P(id: UInt) { x: UInt } event E(UInt) state last: UInt external f(p: UInt) { last = p emit E(p) return p } }"),
    ("contract C { entity P(id: bytes32) { x: UInt } event E(bytes32) external f(p: P) { emit E(p) } }",
     "contract C { entity P(id: bytes32) { x: UInt } event E(bytes32) external f(p: bytes32) { emit E(p) } }"),
    # The fields of a relation are written like those of a record.
    ("contract C { relation r(address, address) { x: UInt y, z: bool } external f(a: address) { r(caller, a).x += 1 r(a, caller).z = true } }",
     "contract C { relation r(address, address) { x: UInt y: bool z: bool } external f(a: address) { r(caller, a).x += 1 r(a, caller).z = true } }"),
    # A method without any effect is a view.
    ("contract C { state n: UInt external f(a: UInt) { require a > n return a } }",
     "contract C { state n: UInt external view f(a: UInt) { require a > n return a } }"),
]
# These methods are no views: one writes, one emits, one takes ether, one calls a method that may write.
CHANGING = ("contract C { " + TOKEN + HOLDER + "event L(UInt) external a() { n = 1 } external b() { emit L(1) } "
            "external payable c() { } external d() { require call t.transfer(self, 1) } }")
PEER = ("interface I { ping(): bool } endpoint P using I entity U(o: address) { x: UInt } "
        "external view look() { return 1 } ")
# A body, conditions that the list must contain and conditions that it must not contain.
# Completeness is a theorem (Hence/Core/Spec/Explained.lean), this fixes what is left out.
BANK = ("entity U(a: address) { x: UInt y: UInt z: uint8 w: UInt } state n0: UInt state n1: UInt "
        "invariant sum(U.x) == n0 invariant sum(U.y) == n1 ")
EXPLAINED = [
    ("error Lost(UInt, address) state n: uint256 external f() { send(caller, n) else Lost(n, self) n += 1 }",
     ["caller does not accept the ether, or there is too little of it [Lost(n, self)]"], []),
    ("external f() { send(caller, 5) else \"refused\" }", ["there is too little of it [\"refused\"]"], []),
    ("external f() { send(caller, 5) }", ["there is too little of it"], ["too little of it ["]),
    ("transition area(a: UInt, b: UInt) { if a == 0 { return 1 } return a * b } "
     "external view f(a: UInt, b: UInt) { let n = area(a, b) return n }", ["n does not fit uint256 in result"], []),
    ("external view f(a: UInt, b: UInt) { require b <= a return a - b }", ["a < b"], ["undefined"]),
    ("external view f(a: UInt, b: UInt) { return if b < a then a - b else 0 }", [], ["undefined"]),
    ("const owner = 0x00997970c51812dc3a010c7d01b50e0d17dc79c8 external f() { require caller == owner }",
     ["caller != 0x00997970c51812dc3a010c7d01b50e0d17dc79c8"], []),
    ("external view f(a: UInt, b: UInt) { return a - b }", ["a < b, so the difference is undefined"], []),
    ("external view f(a: UInt, b: UInt) { require b > 0 return a / b + a / 2 }", [], ["undefined"]),
    ("external view f(a: UInt, b: UInt) { return a / b }", ["b == 0, so the quotient is undefined"], []),
    (PEER + "external f(p: P, a: address, b: UInt) { let u = U(a) require b <= u.x require call p.ping() u.x -= u.x - b }",
     [], ["undefined"]),
    (PEER + "external f(p: P, a: address, b: UInt) { let u = U(a) require b <= u.x require call p.ping() during (look) "
     "u.x -= u.x - b }", ["U(u).x < b, so the difference is undefined"], []),
    # Entries of a valid state fit one word, and invariants bound them further.
    ("state x: UInt external view f() = x external view g() = 2 * x", ["2 * x does not fit"], [": x does not fit"]),
    ("state x: UInt invariant x <= 10 external view g() = 2^250 * x", [], ["does not fit"]),
    ("state x: UInt invariant x <= 100 external view g() = 2^250 * x", ["2^250 * x does not fit"], []),
    ("enum E { a, b } state r: UInt[E] invariant r[a] + 2 * r[b] <= 60 external view g() = r[a] * 2^250 external view h() = r[b] * 2^251",
     ["r[1] * 2^251 does not fit"], ["r[0] * 2^250 does not fit"]),
    ("enum E { a, b } state r: UInt[E] invariant each k in E { r[k] <= 7 } external view g(k: E) = r[k] * 2^253", [], ["does not fit"]),
    ("entity U(a: address) { x: UInt } state n: UInt invariant sum(U.x) == n invariant n <= 7 external view g(u: U) = u.x * 2^253",
     [], ["does not fit"]),
    ("external view f(a: UInt, b: UInt) { require a + b <= 2^256 - 1 return b }", [], ["b does not fit"]),
    # The recipient takes the debit, unless another rule has a say.
    (BANK + "external f(u: U, v: U, n: UInt) { u.x -= n v.x = ? }", ["U(u).x at entry does not cover"], ["satisfies the invariants"]),
    (BANK + "invariant each u: U, u.x <= 9 external f(u: U, v: U, n: UInt) { u.x -= n v.x = ? }", ["no value of U(v).x"], []),
    (BANK + "external f(v: U, n: UInt) { n0 = n v.x = ? }", ["no value of U(v).x"], []),
    (BANK + "external f(u: U, v: U, n: UInt) { u.x += n v.x = ? }", ["no value of U(v).x"], []),
    (BANK + "external f(u: U, v: U, n: UInt) { u.y -= n v.x = ? }", ["no value of U(v).x"], []),
    (BANK + "external f(u: U, v: U, n: UInt) { u.z = n v.x = ? }", ["no value of U(v).x"], []),
    (BANK + "external f(u: U, v: U, n: UInt) { u.x -= n v.x = ? u.w += n }", [], ["satisfies the invariants"]),
    (BANK.replace("x: UInt", "x: uint8") + "external f(u: U, v: U, n: UInt) { u.x -= n v.x = ? }", ["no value of U(v).x"], []),
]

# The conditions of an assumption, and the laws in the export or a part of the message.
FEED = ("interface F { view price(): UInt view quote(n: UInt): UInt view ok(a: address): bool view two(): (UInt, UInt) "
        "touch() view each_(xs: UInt[E]): UInt[E] } ")
ASKING = ("contract C { enum E { a, b } endpoint S using F assumed A state feed: S state sold: UInt const cap = 100 "
          "external f(n: UInt) { let _ = call feed.price() let _ = call feed.quote(n) let _ = call feed.each_([n, n]) } }")
ASSUMED = [
    ("price() > 0", ["0 < price()"]),
    ("price() > 0 && price() < 10 quote(m) <= 2 * m", ["0 < price() && price() < 10", "quote(n) <= 2 * n"]),
    ("price() > 0 price() < 10", ["0 < price() && price() < 10"]),
    ("price() > cap", ["100 < price()"]),
    ("each k in E { each_(xs)[k] <= xs[k] }", ["each_(xs)[0] <= xs[0] && each_(xs)[1] <= xs[1]"]),
    ("ok(who)", []),  # The contract never asks for it.
    ("price() < price()", "no answer of price() was found that obeys A"),
    ("price() > 0 price() < 1", "no answer of price() was found that obeys A"),
    ("price() >= 2^256", "no answer of price() was found that obeys A"),
    ("quote(n) < n", "no answer of quote(0) was found that obeys A"),
    ("price() > sold", "only about the arguments and the answer of one call"),
    ("price() > now", "only about the arguments and the answer of one call"),
    ("price() > quote(n)", "one condition of an assumption speaks about one answer"),
    ("quote(n) > quote(m)", "one condition of an assumption speaks about one answer"),
    ("quote(3) > 0", "write names for the arguments of quote"),
    ("quote(n, m) > 0", "F has no method quote with 2 arguments"),
    ("cap > 0", "speaks about an answer of F"),
    ("two() > 0", "two does not return one value"),
    ("touch()", "touch does not return one value"),
]
# Declarations, and the fields that only count with the most that one entry adds.
# That the numbers are bounds is a theorem (Hence/Core/Spec/Counters.lean).
COUNTED = [
    ("external f() { n += 1 }", {"n": 1}),
    ("external f(x: UInt) { n += 1 if x > 0 { n += 2 } else { n += 5 } n += 1 } external g() { n += 3 }", {"n": 7}),
    ("external f(who: address) { r(who) += 1 r(caller) += 1 }", {"r": 2}),
    ("external f(x: UInt) { n += if x > 3 then 1 else 0 }", {"n": 1}),
    ("external f(xs: UInt[E]) { n += sum k in E { if xs[k] > 0 then 1 else 0 } }", {"n": 2}),
    ("transition t() { n += 2 } external f() { t() t() }", {"n": 4}),
    ("receive() { n += 1 } external f(x: UInt) { n -= x }", {"n": 1}),
    ("receive any() { n += 1 } external f(x: UInt) { n -= x }", {"n": 1}),
    ("external f(x: UInt) { n += x }", {}),
    ("external f() { n += n }", {}),
    ("external f() { n += 1 } external g(x: UInt) { n = x }", {}),
    ("constructor(x: UInt) { n = x } external f() { n += 1 }", {}),
    ("invariant n >= 1 constructor() { n = 1 } external f() { n = ? }", {}),
    ("external f(x: UInt) { n -= x }", {}),
]


def run(*args):
    return subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", *map(str, args)],
                          cwd=ROOT, capture_output=True, text=True)


# Lines of the `abi` section, and what --check says or the external signatures of the contract.
OUTSIDE = '''
  enum Coin { a, b }
  interface Pool { quote(i: Coin): UInt  pay(to: address, n: UInt): bool }
  endpoint P using Pool
  event Paid(address, Coin, address, address, address)
  constructor(n: UInt) { }
  external trade(i: Coin, xs: UInt[Coin], p: P) { require call p.pay(self, 1)  let _ = call p.quote(i)  emit Paid(self, i, self, self, self) }
  external view name() = "Quotes"
  external view places() = 18
'''
USUAL = ["constructor(uint256)", "trade(uint256,uint256[2],address)", "name():string", "places():uint256",
         "Paid(+address,uint256,+address,+address,address)", "pay(address,uint256):bool", "quote(uint256):uint256"]
ABI = [
    ("", USUAL),
    ("constructor(uint8) trade(int128, uint256[2], address) name(): bytes32 places(): uint8 "
     "event Paid(address, indexed uint8, address, address, indexed address) Pool.quote(int128): uint8 Pool.pay(address, uint256): bool?",
     ["constructor(uint8)", "trade(int128,uint256[2],address)", "name():bytes32", "places():uint8",
      "Paid(address,+uint8,address,address,+address)", "pay(address,uint256):bool?", "quote(int128):uint8"]),
    ("trade(uint256, uint256[2], address) event Paid(indexed address, uint256, indexed address, indexed address, address)", USUAL),
    ("trade as create(int128, uint256[2], address) name as state(): bytes32 Pool.quote as emit(int128): uint8",
     ["create(int128,uint256[2],address)", "state():bytes32", "emit(int128):uint8", USUAL[0], *USUAL[3:6]]),
    ("constructor(bytes4) trade(bytes1, bytes3[2], address) places(): bytes32 event Paid(address, indexed bytes16, address, address, indexed address) Pool.quote(bytes4): bytes31",
     ["constructor(bytes4)", "trade(bytes1,bytes3[2],address)", USUAL[2], "places():bytes32", "Paid(address,+bytes16,address,address,+address)", USUAL[5],
      "quote(bytes4):bytes31"]),
    ("places(): bytes33", "uint256 cannot travel as bytes33"),
    ("places(): bytes0", "uint256 cannot travel as bytes0"),
    ("trade(bytes4, uint256[2], bytes20)", "address cannot travel as bytes20"),
    ("places as name(): uint8", "name() is declared twice"), ("trade as 5(int128, uint256[2], address)", "expected a name, found 5"),
    ("event Paid as state(address, uint256, address, address, address)", "expected ("), ("sell as state(uint256)", "there is no sell with 1 values"),
    # The report calls ether without calldata receive(), and the upgrade has no method in the source.
    ("trade as receive(int128, uint256[2], address)", ["receive(int128,uint256[2],address)", *USUAL[:1], *USUAL[2:]]),
    ("places as receive()", "line 10: receive() is the name for ether without calldata, so this method needs another name"),
    ("view receive = 5", "receive() is the name for ether without calldata"), ("places as constructor()", "expected a name, found constructor"),
    ("constructor(address) = upgrade", "the method that upgrades has a name of its own, as in install(address) = upgrade"),
    ("event install(address) = upgrade", "the method that upgrades has a name of its own, as in install(address) = upgrade"),
    ("Coin.install(address) = upgrade", "the method that upgrades has a name of its own, as in install(address) = upgrade"),
    ("setCode as install(address) = upgrade", "the method that upgrades has no name in the source, so write install(address) = upgrade"),
    ("trade(int128)", "there is no trade with 1 values"),
    ("Pool.sell(uint256)", "there is no Pool.sell with 1 values"),
    ("event Sold(uint256)", "there is no event Sold with 1 values"),
    ("name(): uint8", "string cannot travel as uint8"),
    ("name(): bool?", "string cannot travel as bool?"),
    ("Pool.pay(address, bool?): bool", "uint256 cannot travel as bool?"),
    ("places(): address", "uint256 cannot travel as address"),
    ("places(): uint7", "uint256 cannot travel as uint7"),
    ("trade(int128, uint256[3], address)", "uint256[2] cannot travel as uint256[3]"),
    ("places(): (uint8, uint8)", "the abi section lists another number of values"),
    ("places(): uint8 places(): uint16", "declared twice"),
    ("event Paid(indexed address, indexed uint256, indexed address, indexed address, address)", "at most three indexed values"),
]


# What is read with more parentheses than written: the text, and for each such condition its line and its reading.
READ = [
    ("state a, b: UInt  invariant a + b <= 100  invariant (a + b) <= 100  invariant a <= b", [(1, "invariant (a + b) <= 100")]),
    ("state a, b, c: UInt  external f(x: UInt) {\n require a / b * c >= x &&\n   x > 0 else \"few\"\n require (((a / b) * c)) >= (x)\n a = min ? { a * b >= x } }",
     [(2, "require (((a / b) * c) >= x) && (x > 0)"), (5, "min ? { (a * b) >= x }")]),
    # The rows without a choice: a chain of one operator, a power of numbers, a comment and a string with parentheses.
    ("state a, b, c: UInt  external f(x: UInt) { require (a + b + c) <= 2^200 // ) (\n require (a * b * c) >= x else \"a) * (b\" }", []),
    ("state p, q: bool state a, b: UInt  external f() { require !p == q  if a > 1 && p { b = 1 } a = if p then 1 else a + 1 } ",
     [(1, "require (!p) == q"), (1, "if (a > 1) && p")]),
    ("state a, b: UInt  external f(x: UInt) { a = ? { a + (if x > b then 1 else a - b) == x } }",
     [(1, "? { (a + (if x > b then 1 else (a - b))) == x }")]),
    ("enum E { u, v } entity U(o: address) { x: UInt } state w: UInt[E] state t: UInt  invariant each m: U, m.x <= t + 1 "
     "invariant each k in E { w[k] * 2 <= t } invariant sum(U.x) == t + 1 invariant nondecreasing((t + 1) / (w[u] + 1))",
     [(1, "invariant each m: U, m.x <= (t + 1)"), (1, "invariant each k in E { (w[k] * 2) <= t }"), (1, "invariant sum(U.x) == (t + 1)")]),
    ("entity P(i: UInt) { n: UInt } relation r(P, address): UInt  invariant each p: P, a: address, r(p, a) <= p.n + 1",
     [(1, "invariant each p: P, a: address, r(p, a) <= (p.n + 1)")]),
    ("interface F { rate(): UInt }  assumption A of F { rate() > 0 && rate() < 9\n rate() != 7 }  external f(x: UInt) where x > 1 + 2 { }",
     [(1, "assumption A: (rate() > 0) && (rate() < 9)"), (2, "where x > (1 + 2)")]),
    # A name for a condition is shown in any case, since the reasons to revert say only the name.
    ("state a, b: UInt  external f(x: UInt) {\n let late = x > a\n let ok = !late && x < b || a == b\n let y = x + 1\n require late || ok else \"no\"\n b = y }",
     [(2, "let late = x > a"), (3, "let ok = ((!late) && (x < b)) || (a == b)")]),
    # Values are shown if they multiply a rounded quotient and leave out a pair of parentheses.
    ("state a, b, c, d, e: UInt  function f(x) = x / 3 * 2  external g(x: UInt) {\n let y = a / b * c + 1\n d = x * (a / b)  e += (a / b + 1) * x\n"
     " let z = a * b / c + y  a -= if x > b + 1 then x / 2 * 3 else 0  return b * x / c * 2 + z }",
     [(1, "= (x / 3) * 2"), (2, "= ((a / b) * c) + 1"), (3, "+= ((a / b) + 1) * x"), (4, "-= if x > (b + 1) then (x / 2) * 3 else 0"),
      (4, "return (((b * x) / c) * 2) + z")]),
    ("state a, b, c: UInt  external f(x: UInt) { let y = min ? { a / 3 * y >= x + 1 }  c = x * a / 2  a = if x > b + 1 then x / 2 else 0  return y }",
     [(1, "min ? { ((a / 3) * y) >= (x + 1) }"), (1, "if x > (b + 1)")]),
]


def signatures(spec):
    """Everything another program sees of a contract, `+` for an indexed value."""
    def row(name, inputs, outputs=()):
        show = lambda s: "+" * s.get("indexed", False) + s["abi"] + "?" * s.get("optional", False)
        return f"{name}({','.join(map(show, inputs))})" + ":" * bool(outputs) + ",".join(map(show, outputs))
    out = {row(x.get("signature", x["name"]).partition("(")[0], x["inputs"], x.get("outputs", ())) for x in [spec["constructor"], *spec["methods"], *spec["events"]]}

    def calls(x):
        if isinstance(x, dict):
            if "method" in x and x.get("op") == "call":
                out.add(row(x["method"]["name"], x["method"]["inputs"], x["method"]["outputs"]))
            x = list(x.values())
        if isinstance(x, list):
            for y in x:
                calls(y)
    calls([m["body"] for m in spec["methods"]])
    return out


def plain(spec):
    """A specification without its lines, the names of its inputs and the order of its methods."""
    methods = [m | {"inputs": [s | {"name": ""} for s in m["inputs"]]} for m in spec["methods"]]
    rest = {k: v for k, v in spec.items() if k not in ("file", "methods")}
    return re.sub(r'"line": \d+', '"line": 0', json.dumps([rest, sorted(methods, key=lambda m: m["signature"])]))


def library_token():
    """A token that extends the one of the library is the same specification as a token that says everything itself."""
    text = (ROOT / "examples/tokens/OpenTwo.hence").read_text().replace("Open Two", "Open Token").replace("OP2", "OPN")
    with tempfile.TemporaryDirectory() as tmp:
        for library in (ROOT / "examples/core/tokens").glob("*.hence"):
            (Path(tmp) / library.name).write_text(library.read_text())
        path = Path(tmp) / "OpenTwo.hence"
        path.write_text(text.replace("../core/tokens/", ""))
        short, whole = run(path), run("examples/tokens/OpenToken.hence")
    if short.returncode or whole.returncode or plain(json.loads(short.stdout)) != plain(json.loads(whole.stdout)):
        yield f"the token of the library differs from OpenToken\n    {short.stderr}{whole.stderr}"


def main():
    failures = list(library_token())
    files = subprocess.run(["git", "ls-files", "examples/*.hence", "tests/auto/*.hence", "tests/formula/*.hence"], cwd=ROOT, capture_output=True, text=True).stdout.split()
    files = [f for f in files if "/properties/" not in f]  # See test_properties.py.
    for texts, expected in PROTOCOLS:
        with tempfile.TemporaryDirectory() as tmp:
            for name, text in texts.items():
                (Path(tmp) / name).parent.mkdir(exist_ok=True)
                (Path(tmp) / name).write_text(text)
            got = run("--check", Path(tmp) / "M.hence").stdout.strip().replace(tmp + "/", "")
            if got != expected:
                failures.append(f"imports\n    expected: {expected}\n    got: {got}")
            if len(texts) == 4 and "lib/A.hence, line 2: a < b" not in run("--reverts", Path(tmp) / "M.hence").stdout:
                failures.append("a condition of an imported contract is shown at the wrong place")
    rows = run("--check", *files).stdout.splitlines()
    if len(rows) != len(files):
        failures.append(f"checked {len(rows)} of {len(files)} files")
    for file, row in zip(files, rows):
        if row.startswith("ok") == (file in UNSUPPORTED):
            failures.append(row)
    for name, file in GOLDEN.items():
        got = json.loads(run(file).stdout)
        golden = HERE / f"{name}.json"
        if "--update" in sys.argv:
            golden.write_text(json.dumps(got, indent=1) + "\n")
        elif json.loads(golden.read_text()) != got:
            failures.append(f"{golden.name} differs")
    with tempfile.TemporaryDirectory() as tmp:
        for k, forms in enumerate(SAME):
            got = []
            for text in forms:
                path = Path(tmp) / f"same{k}.hence"
                path.write_text(text)
                got.append(run(path))
            if got[0].returncode or got[0].stdout != got[1].stdout:
                failures.append(f"{forms[0]}\n    means something else than\n    {forms[1]}\n    {got[0].stderr}{got[1].stderr}")
        for k, (text, expected) in enumerate(READ):
            path = Path(tmp) / f"read{k}.hence"
            path.write_text("contract C { " + text + " }")
            got = run("--readings", "--json", path)
            rows = json.loads(got.stdout or "null")
            if got.returncode or [(r["line"], r["reading"]) for r in rows] != expected:
                failures.append(f"readings of {text}\n    expected: {expected}\n    got: {got.stderr or rows}")
        for k, (laws, expected) in enumerate(ASSUMED):
            path = Path(tmp) / f"assumed{k}.hence"
            path.write_text(FEED + "assumption A of F { " + laws + " } " + ASKING)
            got = run(path)
            if got.returncode:
                good = isinstance(expected, str) and expected in got.stderr
            else:
                rows = json.loads(got.stdout)["assumptions"]
                good = [r["condition"] for r in rows] == expected and all(
                    ("witness" if r["method"].endswith("()") else "sample") in r for r in rows)
            if not good:
                failures.append(f"assumption {{ {laws} }}\n    expected: {expected}\n    got: {got.stderr or [r['condition'] for r in rows]}")
        for k, (body, expected) in enumerate(COUNTED):
            path = Path(tmp) / f"counted{k}.hence"
            path.write_text("contract C { state n: UInt relation r(address): UInt enum E { a, b } " + body + " }")
            got = run(path)
            if got.returncode or {c["table"]: c["step"] for c in json.loads(got.stdout)["counters"]} != expected:
                failures.append(f"counters of {body}\n    expected: {expected}\n    got: {got.stderr or json.loads(got.stdout)['counters']}")
        path = Path(tmp) / "changing.hence"
        path.write_text(CHANGING)
        if any(m["view"] for m in json.loads(run(path).stdout)["methods"]):
            failures.append("a method that changes something is a view")
        for k, (lines, expected) in enumerate(ABI):
            path = Path(tmp) / f"abi{k}.hence"
            path.write_text("contract C {" + OUTSIDE + (f"  abi {{ {lines} }}\n" if lines else "") + "}")
            answer = run(path)
            if answer.returncode:
                good = isinstance(expected, str) and expected in answer.stderr
            else:
                good = not isinstance(expected, str) and signatures(json.loads(answer.stdout)) == set(expected)
            if not good:
                got = answer.stderr or signatures(json.loads(answer.stdout))
                failures.append(f"abi {{ {lines} }}\n    expected: {expected}\n    got: {got}")
        paths = []
        for k, (body, _) in enumerate(REJECTED):
            paths.append(Path(tmp) / f"{k}.hence")
            paths[-1].write_text("contract C { " + body + " }")
        rows = run("--check", *paths).stdout.splitlines()
        if len(rows) != len(REJECTED):
            failures.append("a rejected source produced no result")
        for k, body in enumerate(APART):
            path = Path(tmp) / f"apart{k}.hence"
            path.write_text("interface I { hello() } contract C { endpoint P using I " + body + " }")
            if (got := run(path)).returncode:
                failures.append(f"{body}\n    is refused: {got.stderr}")
        for (body, message), row in zip(REJECTED, rows):
            if row.startswith("ok") or message not in row:
                failures.append(f"{body}\n    expected: {message}\n    got: {row}")
        for k, (body, present, absent) in enumerate(EXPLAINED):
            path = Path(tmp) / f"explained{k}.hence"
            path.write_text("contract C { " + body + " }")
            got = run("--reverts", path).stdout
            if not got or any(x not in got for x in present) or any(x in got for x in absent):
                failures.append(f"conditions of {body}\n    expected: {present}, not {absent}\n    got: {got}")
    for command in (["lake", "build", "Hence.Core.Spec.Constants"], ["lake", "env", "lean", "tests/core/spec/constants.lean"]):
        got = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        if got.returncode:
            failures.append(f"constants.lean\n{got.stdout[-1500:]}{got.stderr[-1500:]}")
            break
    count, _, claims, wrong = test_grammar.check()
    *_, differ = test_language.check()
    failures += differ
    failures += wrong
    for f in failures:
        print("FAIL", f)
    print(f"{len(files)} sources, {count} random expressions and lists of statements, {claims} random claims, {len(PROTOCOLS)} protocols of several files, {len(GOLDEN)} golden files, {len(REJECTED)} rejected sources, {len(APART)} with two changes of a field, {len(ABI)} abi sections, {len(EXPLAINED)} lists of conditions, {len(SAME)} pairs of notations, {len(READ)} lists of readings, {len(COUNTED)} lists of counters, {len(ASSUMED)} assumptions, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
