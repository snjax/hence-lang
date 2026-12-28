#!/usr/bin/env python3
"""Mistakes in the code for strings, each of which the certificate has to reject.

  python3 -B scripts/test_core_strings.py          build the correct contract and every damaged one
  python3 -B scripts/test_core_strings.py NAME...  only these

Each mistake changes the compiler, not the bytes, so the layout and the claims of the package are those of a compiler
that makes this mistake. The source, tests/core/small/Caption.hence, stores, compares and returns a string. Exactly
those methods must stay open that are wrong then. So a mistake in the stored words cannot hide behind one in an answer.
"""
import inspect
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import textwrap

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = str(ROOT / "scripts"), str(ROOT)
import core
from backend.core import stock, texts

SOURCE = ROOT / "tests/core/small/Caption.hence"
CREATE, PUT, SAME, ECHO = "constructor", "put(string)", "same(string)", "echo(string)"
# A line of a method of the compiler.
OFFSET = stock.Stock, "decode", 'p.guard(p.op("iszero", p.op("shr", 64, head)))'
LENGTH = stock.Stock, "decode", 'p.guard(p.op("le", length, type[1]))'
END = stock.Stock, "decode", 'p.guard(p.op("ge", size, p.op("add", p.op("add", head, 32), length)))'
WORD = stock.Stock, "decode", 'p.op("shl", bits, p.op("shr", bits, raw))'
STORE = stock.Stock, "store", "def store(self, p, table, keys, amount):"
EQUAL = texts.Scope, "expr", "zip(*level(self.words(xs[0]), self.words(xs[1])))"
# Everything that decodes a string. The constructor does it as well: any bytes may follow the creation code.
READERS = {CREATE, PUT, SAME, ECHO}
# What stands there instead, and the methods that are wrong then.
CASES = {
    "correct": (None, None, set()),
    # The sum of a large offset and four wraps around, and the string is read from somewhere else.
    "offset": (OFFSET, "pass", READERS),
    # The specification reverts, the code stores a length for which there is no room.
    "length": (LENGTH, "pass", READERS),
    "one byte too long": (LENGTH, 'p.guard(p.op("le", length, type[1]+1))', READERS),
    # Bytes behind the end of the calldata count as zeros.
    "end": (END, "pass", READERS),
    "end without the length word": (END, 'p.guard(p.op("ge", size, p.op("add", head, length)))', READERS),
    # A caller must not lose a string that is as long as the calldata allows.
    "end too early": (END, 'p.guard(p.op("gt", size, p.op("add", p.op("add", head, 32), length)))', READERS),
    # Bytes behind the end of the string come into the storage, equal strings differ, and answers have other bytes.
    "padding": (WORD, "raw", READERS),
    "one byte of padding": (WORD, 'p.op("shl", p.op("sub", bits, 8), p.op("shr", p.op("sub", bits, 8), raw))', READERS),
    # Shorter strings leave the last word of a longer one. The words behind the end are not zero then.
    "old bytes": (STORE, STORE[2] + '\n    if table.endswith(".1"):\n        return', {CREATE, PUT}),
    # "a" and "a\0" have the same words and different lengths.
    "equal without the length": (EQUAL, "zip(*level(self.words(xs[0])[1:], self.words(xs[1])[1:]))", {SAME}),
}


def attempt(place, new):
    """The reason for which the package is rejected and the open conditions. None if it verifies."""
    if place:
        owner, name, old = place
        before = getattr(owner, name)
        text = textwrap.dedent(inspect.getsource(before))
        if text.count(old) != 1:
            raise SystemExit(f"{owner.__name__}.{name} has another form, adapt this test: {old}")
        scope = {}
        exec(text.replace(old, new), vars(sys.modules[owner.__module__]), scope)
        setattr(owner, name, scope[name])
    try:
        with TemporaryDirectory(prefix="hence-strings-") as tmp:
            core.build(SOURCE, Path(tmp) / "package", 16777216)
    except core.Rejected as exc:
        return exc.reason, exc.open
    finally:
        if place:
            setattr(owner, name, before)


def main():
    names = sys.argv[1:] or list(CASES)
    core.tactics("compiled")
    wrong = []
    for name in names:
        place, new, methods = CASES[name]
        out = attempt(place, new)
        found = {str(row["method"]) for row in out[1]} if out else set()
        good = found == methods and (out is None or out[0] == "condition")
        print(f"{name}: {f'{out[0]} in ' + ', '.join(sorted(found)) if out else 'verified'}{'' if good else '  WRONG'}", flush=True)
        if not good:
            wrong.append(name)
    raise SystemExit(f"wrong: {', '.join(wrong)}" if wrong else 0)


if __name__ == "__main__":
    main()
