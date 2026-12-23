#!/usr/bin/env python3
"""Regression test of the Core specification parser and its JSON export.
Run after `lake build Hence.Core.Spec.Export Hence.Core.Spec.Reverts`.
With --update the golden files are rewritten."""
import json, re, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
GOLDEN = {"Token": "examples/fixed/Token.hence", "Limits": "examples/auto/Limits.hence"}
# Address-constant columns and `boundary` have no counterpart in the Core grammar.
# `formula` is written `function`.
UNSUPPORTED = {
    "examples/auto/CreditLines.hence", "examples/auto/curves/FeeBand.hence", "examples/auto/curves/TwoWay.hence",
    "examples/auto/formulas/Pair.hence", "examples/auto/formulas/Seats.hence",
}
# These need the contracts of another file.
JOINED = {"examples/core/uniswap/Factory.hence": ["examples/core/uniswap/Exchange.hence"]}
# A body or a set of declarations, and a part of the expected message.
REJECTED = [
    ("state x: UInt external f() { x = 1 x = y }", "unknown name y"),
    ("state x: UInt external view f() { x = 1 return x }", "a view cannot change anything"),
    ("state x: UInt external f(x: UInt) { }", "x is already defined"),
    ("state x: address external f() { x += 1 }", "expected"),
    ("external f(a: UInt) { let b = min ? { c >= a } }", "unknown name c"),
    ("state x: UInt invariant x <= msg.value", "cannot depend on the caller"),
    ("external f() { return 1 return 2 }", "nothing can follow return"),
    ("external f(a: UInt) { if a > 0 { return 1 } return zero }", "different return types"),
    ("external f(a: UInt) = a external f(b: UInt) = b", "declared twice"),
    ("interface I { ping(): bool } endpoint P using I certified X external f(p: P) { require call p.ping() }",
     "cannot supply a certified P"),
    ("interface I { ping(): bool } endpoint P using I certified X external f(a: address) { let p = P(a) }",
     "not a certified P"),
    ("interface I { ping(): bool } endpoint P using I external view f(p: P) { let x = call p.ping() return x }",
     "a view cannot call ping"),
    ("enum E { a, b } state x: UInt[E] external f() { x[2] = 1 }", "outside E"),
    ("external f(a: UInt) { require a < 1 < 2 }", "cannot be chained"),
    ("guard transient", "closed to reentry by default"),
    ("state x: UInt external f() { invariant x > 1 x = 2 }", "selects no unknown field"),
    ("function f(a) = a function f(b) = b", "line 1: name f is declared twice"),
    ("state x: UInt function x() = 1", "name x is declared twice"),
    ("event E(UInt) event E(address)", "event E is declared twice"),
    ("enum E { a } state x: UInt[E] invariant each k in E { x[k] + msg.value > 0 }", "cannot depend on the caller"),
    ("external f() {", "line 1: "),
    ("state x: UInt external f(n: UInt) { if n == 0 { return 1 } x = n }", "does not return a value on every path"),
    ("transition g(n: UInt) { if n == 0 { return 5 } } external view f(n: UInt) { let y = g(n) return y }",
     "does not return a value on every path"),
    ("enum E { a, b } external view f(n: UInt) { let xs = each k in E { if n == 0 { return 1 } return 2 } return xs[a] }",
     "returns only at its end"),
    ("state x: UInt external f() { g() } transition g() { x = 1 }", "declared before it is used"),
    ("entity U(o: address) { n: UInt } transition g(u: U) { u.n = 1 } external f(a: address) { g(a) }",
     "expected U, found address"),
]
PEER = ("interface I { ping(): bool } endpoint P using I entity U(o: address) { x: UInt } "
        "external view look() { return 1 } ")
# A body, conditions that the list must contain and conditions that it must not contain.
# Completeness is a theorem (Hence/Core/Spec/Explained.lean), this fixes what is left out.
EXPLAINED = [
    ("transition area(a: UInt, b: UInt) { if a == 0 { return 1 } return a * b } "
     "external view f(a: UInt, b: UInt) { let n = area(a, b) return n }", ["n does not fit uint256 in result"], []),
    ("external view f(a: UInt, b: UInt) { require b <= a return a - b }", ["a < b"], ["undefined"]),
    ("external view f(a: UInt, b: UInt) { return if b < a then a - b else 0 }", [], ["undefined"]),
    ("external view f(a: UInt, b: UInt) { return a - b }", ["a < b, so the difference is undefined"], []),
    ("external view f(a: UInt, b: UInt) { require b > 0 return a / b + a / 2 }", [], ["undefined"]),
    ("external view f(a: UInt, b: UInt) { return a / b }", ["b == 0, so the quotient is undefined"], []),
    (PEER + "external f(p: P, a: address, b: UInt) { let u = U(a) require b <= u.x require call p.ping() u.x -= u.x - b }",
     [], ["undefined"]),
    (PEER + "external f(p: P, a: address, b: UInt) { let u = U(a) require b <= u.x require call p.ping() during (look) "
     "u.x -= u.x - b }", ["U(u).x < b, so the difference is undefined"], []),
]


def run(*args):
    return subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", *map(str, args)],
                          cwd=ROOT, capture_output=True, text=True)


def main():
    failures = []
    files = subprocess.run(["git", "ls-files", "examples/auto/*.hence", "examples/ledgers/*.hence", "examples/core/*.hence",
                            "examples/fixed/*.hence", "tests/auto/*.hence"], cwd=ROOT, capture_output=True, text=True).stdout.split()
    files = [f for f in files if f not in JOINED]
    for file, others in JOINED.items():
        if run("--check", "--join", *others, file).returncode:
            failures.append(f"{file} joined with {others}")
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
    # A condition for every member of a finite set is the same as one written condition for each.
    pair = ["invariant each k in E { x[k] <= 5 }", "invariant x[a] <= 5 invariant x[b] <= 5"]
    # Every `hence` block of the language page that is a complete file has to parse.
    page = ROOT / "docs/core-language.md"
    blocks = re.findall(r"```hence\n(contract .*?)```", page.read_text(), re.S) if page.exists() else []
    with tempfile.TemporaryDirectory() as tmp:
        forms = []
        for k, law in enumerate(pair):
            path = Path(tmp) / f"form{k}.hence"
            path.write_text("contract C { enum E { a, b } state x: UInt[E] " + law + " }")
            forms.append(run(path).stdout)
        if not forms[0] or forms[0] != forms[1]:
            failures.append("the short form of an invariant means something else")
        for k, block in enumerate(blocks):
            path = Path(tmp) / f"block{k}.hence"
            path.write_text(block)
            answer = run("--check", path)
            if answer.returncode:
                failures.append(f"{page.name}, block {k + 1}: {answer.stdout}")
        paths = []
        for k, (body, _) in enumerate(REJECTED):
            paths.append(Path(tmp) / f"{k}.hence")
            paths[-1].write_text("contract C { " + body + " }")
        rows = run("--check", *paths).stdout.splitlines()
        if len(rows) != len(REJECTED):
            failures.append("a rejected source produced no result")
        for (body, message), row in zip(REJECTED, rows):
            if row.startswith("ok") or message not in row:
                failures.append(f"{body}\n    expected: {message}\n    got: {row}")
        for k, (body, present, absent) in enumerate(EXPLAINED):
            path = Path(tmp) / f"explained{k}.hence"
            path.write_text("contract C { " + body + " }")
            got = run("--reverts", path).stdout
            if not got or any(x not in got for x in present) or any(x in got for x in absent):
                failures.append(f"conditions of {body}\n    expected: {present}, not {absent}\n    got: {got}")
    for f in failures:
        print("FAIL", f)
    print(f"{len(files) + len(JOINED)} sources, {len(GOLDEN)} golden files, {len(REJECTED)} rejected sources, {len(EXPLAINED)} lists of conditions, {len(blocks)} documentation blocks, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
