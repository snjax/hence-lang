"""A rejection says in the words of the source what a call can break.

    python3 -B scripts/test_core_open.py

Each source has a mistake. The report has to name the invariant with its line, or the field for which `= ?` has several
values, and give the numbers of a call. They are computed again here: the state before the call satisfies the invariant,
and the state after it does not, or both values are allowed.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]
import core
import core_explain
import core_solvers

VAULT = (ROOT / "examples/core/Vault.hence").read_text().replace('"tokens/ERC20.hence"', '"ERC20.hence"')
TOKEN = (ROOT / "examples/core/tokens/ERC20.hence").read_text()
SHARE = "    Holder(caller).shares += minted\n"
ROUNDED = "max ? { minted * (assets + 1) <= amount * (supply + virtual) }", "min ? { minted * (assets + 1) >= amount * (supply + virtual) }"
CAP = """contract Cap {
  state held, reserve: UInt
  invariant reserve <= held
  invariant held <= 10^30
  external put(amount: UInt) {
    require held + amount <= 10^30 else "full"
    held += amount
    reserve = ?
  }
}
"""
PRICES = """contract Prices {
  state a, b, c: UInt
  invariant a <= 10^9 && b <= 10^9 && c <= 10^9
  invariant nondecreasing((a + 1) / 1)
  invariant nondecreasing((b + 1) / (c + 1))
  external move(n: UInt) {
    require a + n <= 10^9 && c + n <= 10^9 else "full"
    a += n
    c += n
  }
}
"""
PARTS = """contract Parts {
  entity Member(owner: address) { part: UInt }
  invariant each m: Member, m.part <= 1000
  external put(more: UInt) {
    require more <= 1001
    Member(caller).part = more
  }
}
"""
OPENING = """contract Opening {
  state top: UInt
  invariant top <= 100
  constructor(n: UInt) { require n <= 101 top = n }
}
"""
PAIR = """contract Pair {
  enum Side { left, right }
  state size: UInt[Side]
  invariant size[left] <= size[right]
  invariant size[right] <= 10^9
  external set(to: UInt[Side]) {
    require to[left] <= to[right] + 1 && to[right] <= 10^9
    size = to
  }
}
"""
# The rule is in another file than the method that breaks it.
CUT = """contract Cut {
  state from, until: uint256
  invariant until <= from + 100

  external start() {
    from = now
    until = now + 100
  }
  external cut() {
    require now < until
    from = now
  }
}
"""
# The code finds the number through a function of the table. The engine proves it, with and without the change that the hint
# of a missing proof names.
ENTRY = """contract Entry {
  enum Side { left, right }
  state stock: UInt[Side]
  invariant each k in Side { 1 <= stock[k] && stock[k] <= 2^60 }
  constructor() {
    stock[left] = 1
    stock[right] = 1
  }
  function with(i: Side, y: UInt, k: Side) = if k == i then y else stock[k]
  external view needed(i: Side, kept: UInt) {
    require kept <= 2^100
    let y = min ? { with(i, y, left) * with(i, y, right) >= kept }
    return y
  }
}
"""
# The code stores one of the two fields and computes the other from the invariant, so it never leaves the state that the source asks for.
SEATS = """contract Seats {
  state free, sold: UInt
  invariant free + sold == 500
  constructor() { free = 500 }
  external sell(n: UInt) {
    require n <= free else "sold out"
    free -= n
    sold += n
  }
}
"""
RULE = "contract Rule {\n  state top: UInt\n\n  invariant top <= 100\n}\n"
HEIR = 'import "Rule.hence"\n\ncontract Heir extends Rule {\n  external set(n: UInt) { require n <= 101 top = n }\n}\n'


def rejected(source, **others):
    """The report of a source, as JSON and as text."""
    with TemporaryDirectory(prefix="hence-open-") as tmp:
        for name, text in {"Main": source, "ERC20": TOKEN, **others}.items():
            (Path(tmp) / f"{name}.hence").write_text(text)
        try:
            core.build(Path(tmp) / "Main.hence", Path(tmp) / "package", core.BLOCK)
        except core.Rejected as exc:
            assert exc.reason == "condition", (exc.reason, exc.open)
            return core.refusal(exc)["open"], "\n".join(core_explain.rejection(exc))
    raise AssertionError("the source was accepted")


def numbers(row):
    """The call and the state before and after it."""
    example = row["example"]
    assert "caller" in dict(example["call"]), f"nobody makes the call: {example['call']}"
    return ({k: int(v) for k, v in example["call"]}, {k: int(a) for k, a, _ in example["state"]},
            {k: int(b) for k, _, b in example["state"]})


def breaks(text, line, invariant, holds, source, method, **others):
    """The first row quotes the invariant, and HOLDS, a function of the state before and the state after, fails for its numbers."""
    rows, said = rejected(source, **others)
    row = rows[0]
    assert [(i["line"], i["text"]) for i in row["invariants"]] == [(line, invariant)], row.get("invariants")
    assert row["method"] == method and "unknown" not in row, row
    call, before, after = numbers(row)
    assert holds(before, before) and not holds(before, after), (before, after)
    file = row["invariants"][0].get("file")
    assert f"The call can break the invariant in {file + ', ' if file else ''}line {line}: {invariant}\n    For example with\n" in said, said
    print(f"{text}: {row['example']}", flush=True)
    return call, file


def swapped(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def main():
    core_solvers.find()
    core.built("test_core_open", *core.MODULES)
    core.tactics("compiled")

    price = lambda s, t: (s["assets"] + 1) * (t["supply"] + 10**6) <= (t["assets"] + 1) * (s["supply"] + 10**6)
    call, _ = breaks("rounded in favour of the caller", 15, "nondecreasing((assets + 1) / (supply + virtual))", price,
                     swapped(VAULT, *ROUNDED), "deposit(uint256)")
    assert call["amount"] > 0 and "caller" in call, call
    breaks("a share too much", 13, "sum(Holder.shares) == supply", lambda s, t: t["Holder.shares[caller]"] <= t["supply"],
           swapped(VAULT, SHARE, SHARE.replace("minted", "minted + 1")), "deposit(uint256)")
    breaks("one of two prices", 5, "nondecreasing((b + 1) / (c + 1))", lambda s, t: (s["b"] + 1) * (t["c"] + 1) <= (t["b"] + 1) * (s["c"] + 1),
           PRICES, "move(uint256)")
    call, _ = breaks("a rule for every member", 3, "each m: Member, m.part <= 1000", lambda s, t: t["Member.part[caller]"] <= 1000,
                     PARTS, "put(uint256)")
    assert call["more"] == 1001, call
    call, _ = breaks("a wrong start", 3, "top <= 100", lambda s, t: t["top"] <= 100, OPENING, "constructor")
    assert call["n"] == 101, call
    breaks("a list as argument", 4, "size[left] <= size[right]", lambda s, t: t["size[0]"] <= t["size[1]"], PAIR, "set(uint256[2])")
    _, file = breaks("a rule of another file", 4, "top <= 100", lambda s, t: t["top"] <= 100, HEIR, "set(uint256)", Rule=RULE)
    assert Path(file).name == "Rule.hence", file

    seats = lambda s, t: t["free"] + t["sold"] == 500
    for forgotten in ("free -= n", "sold += n"):
        breaks(f"without {forgotten}", 3, "free + sold == 500", seats, swapped(SEATS, f"    {forgotten}\n", ""), "sell(uint256)")
    # a constructor has no state before it
    breaks("a wrong start of a computed field", 3, "free + sold == 500", lambda s, t: s is t or t["free"] + t.get("sold", 0) == 500,
           swapped(SEATS, "free = 500", "free = 400"), "constructor")

    # Two values of a field, and what the report advises
    rows, said = rejected(CAP)
    _, _, after = numbers(rows[0])
    (field,) = rows[0]["unknown"]
    a, b = map(int, field["values"])
    assert field["field"] == "reserve" and a != b and max(a, b) <= after["held"] and "invariants" not in rows[0], rows[0]
    assert f"The invariants allow more than one value for reserve, such as {a} and {b}\n    `= ?` stands for the only value." in said, said
    for choice in ("min", "max"):
        with TemporaryDirectory(prefix="hence-open-") as tmp:
            source = Path(tmp) / "Cap.hence"
            source.write_text(swapped(CAP, "= ?", f"= {choice} ?"))
            assert core.build(source, Path(tmp) / "package", core.BLOCK)["methods"], choice
    print(f"two values: {rows[0]['example']}", flush=True)

    # The order of block times, which the proof of an invariant does not use
    rows, said = rejected(CUT)
    assert rows[0]["method"] == "cut()" and "as in `require from <= now`" in rows[0]["hint"] and "block times never decrease" in said, said
    with TemporaryDirectory(prefix="hence-open-") as tmp:
        source = Path(tmp) / "Cut.hence"
        source.write_text(swapped(CUT, "require now < until", "require now < until && from <= now"))
        assert core.build(source, Path(tmp) / "package", core.BLOCK)["methods"]

    # A searched number. The engine proves that the code finds it, also without the help that the hint below names.
    for text in (ENTRY, swapped(ENTRY, "    let y = min ? { with(i, y, left) * with(i, y, right) >= kept }\n",
            "    let other = if i == left then stock[right] else stock[left]\n    let y = min ? { y * other >= kept }\n")):
        with TemporaryDirectory(prefix="hence-open-") as tmp:
            file = Path(tmp) / "Main.hence"
            file.write_text(text)
            assert core.build(file, Path(tmp) / "package", core.BLOCK)["methods"]
    # Where the proof of a searched number is missing, the report must not say that the code does not find it.
    exc = core.Rejected("condition", "it is not proved that the code finds the number\n  Spec.choice Spec.Choice.least\n  no proof was found",
                        method="needed(uint8,uint256)", line=13)
    core.unproved(exc.open)
    said = "\n".join(core_explain.rejection(exc))
    assert "The source and the code can be right." in said and "Compute with `let` above it" in said and "does not find" not in said, said
    print("a searched number: the engine proves it, and a missing proof does not blame the code", flush=True)

    # A proof that the kernel does not check is a fault of the engine, and the report says so.
    rows = [dict(goal="it is not proved that the code finds the number\n  (kernel) deep recursion detected"), dict(goal="x ≤ y")]
    core.unproved(rows)
    assert "Lean's kernel could not check it. This is a fault of Hence" in rows[0]["hint"] and "Compute" not in rows[0]["hint"] and "hint" not in rows[1], rows

    # An invariant is quoted only where it can be told apart.
    lines = ["invariant a <= b // always", "invariant a <=", "  b && (c", "  <= d)", "state x: UInt invariant x <= 1", "invariant x <= 1 invariant y <= 1"]
    said = [core.quoted("\n".join(lines), n) for n in (1, 2, 5, 6)]
    assert said == ["a <= b", "a <= b && (c <= d)", None, None], said

    # Without numbers nothing is said to be wrong.
    row = dict(method="f()", line=4, path="success 1", goal="x ≤ y", assumptions=[])
    known = [("invariants", [{"line": 2, "condition": "x <= y"}], "It is not proved that the call keeps the invariant in line 2: x <= y"),
             ("unknown", [{"field": "x", "values": None}], "It is not proved that the invariants allow only one value for x")]
    for key, value, expected in known:
        exc = core.Rejected("condition", "")
        exc.open = [row | {key: value, "example": None}]
        said = "\n".join(core_explain.rejection(exc))
        assert expected in said and ("the source can be right" in said) == (key == "unknown") and "can break" not in said and "more than one" not in said and "For example" not in said, said
    print("open conditions: 9 mistakes are named with numbers that show them")


if __name__ == "__main__":
    main()
