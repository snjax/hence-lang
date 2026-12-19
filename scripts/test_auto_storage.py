"""Storage words, Nat intermediates and static writes across the scalar pipeline."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, auto, checked_image, literal, parse, sample, trial
from auto_ast import initial
from test_auto_branches import ops
from test_auto_word import bypass_static
from verify_auto import audit
from backend.auto_word import MAX, storage_bounds


def flip_comparison(image):
    # Preserve the router, constructor and stack shape.
    position, = [pc for pc, op in ops(image.runtime, image.starts[1]) if op in (0x10, 0x11)]
    code = bytearray(image.runtime)
    code[position] ^= 1
    image.runtime = bytes(code)


def check(base, name, raw, linked):
    data = parse(raw)
    path = base / name
    path.mkdir()
    auto.prepare(path, raw, data)
    image = checked_image(path, data)
    init = literal(path, "creation.hex", 49152)
    print(name, len(init), "creation bytes,", len(image.runtime), "runtime bytes", flush=True)
    if linked:
        audit(path, raw, data, create=True)
    return image, init


ADJUST = b"""contract Adjust {
  state total: uint256
  external adjust(n: Nat, up: bool, down: bool) {
    if up == true { total += n }
    if down == true { total -= n }
  }
}
"""


def flip_credit_guard(image):
    # Target the single credit-only overflow test, leaving the two condition
    # flags and the other three paths intact. trial rebuilds creation bytes.
    code = image.runtime
    pc, = [i for i, op in ops(code, image.starts[0]) if op == 0x10 and code[i-1] == 0x19]
    image.runtime = code[:pc] + b"\x11" + code[pc+1:]


def conditional(base, linked):
    # Neither flag means no write. With both flags, the debit must be
    # covered by the entry balance, regardless of the order of the clauses.
    for name, raw, bounds in [("Adjust", ADJUST, 1), ("Settle", sample("Settle"), 2)]:
        image, _ = check(base, name, raw, linked)
        body = [op for _, op in ops(image.runtime, image.starts[0])]
        assert body.count(0x55) == 3  # SSTORE preserves the static barrier even for net zero.
        # Only the independent credit can overflow on the two-write path.
        assert body.count(0x19) == bounds
    # Complementary guards on assignment vs debit, plus nested conditions,
    # typed errors and a branch-local event in the other methods.
    raw = sample("branches/Reservoir").replace(b"stored: UInt", b"stored: uint256")
    assert b"stored: uint256" in raw
    image, _ = check(base, "Reservoir", raw, linked)
    body = [op for _, op in ops(image.runtime, min(image.starts))]
    assert body.count(0x54) == body.count(0x55) == 4  # drain reads once, writes on either arm.
    if linked:
        trial(base / "wrong-credit", "Reversed conditional credit guard", ADJUST,
              fault=flip_credit_guard, reject=True)


STORED = b"""contract Stored {
  state amount: uint256
  constructor() { amount = (2^256 + 42) - 2^256 }
  external write() { amount = (4 * 22 - 3) / 2 }
  external view read() = amount
}
"""

NOTICE = b"""contract Notice {
  state amount: Nat
  event Added(Nat)
  error Limit(Nat)
  external write(n: Nat) {
    if n < (117 - 5) {
      require n < 50 else Limit((4 * 22 - 2) / 2)
      amount = n + ((4 * 22 - 2) / 2)
      emit Added((4 * 22 - 2) / 2)
    }
  }
}
"""


def wrong_amount(image):
    code = bytearray(image.runtime)
    index = code.index(b"\x60\x2a", min(image.starts))
    code[index+1] += 1
    image.runtime = bytes(code)


def constants(base, linked):
    # Byte-for-byte parity includes the creation prefix and all state effects.
    # Replay the original DSL, so the candidate evaluator is never trusted.
    shared = sample("SharedGrant")
    for name, source, direct in (
        ("Stored", STORED, STORED.replace(b"(2^256 + 42) - 2^256", b"42")
                                 .replace(b"(4 * 22 - 3) / 2", b"42")),
        ("Notice", NOTICE, NOTICE.replace(b"(117 - 5)", b"112").replace(b"(4 * 22 - 2) / 2", b"43")),
        ("Shared", shared.replace(b"= 100", b"= (202 - 2) / 2")
                         .replace(b"+= 40", b"+= (2^256 + 40) - 2^256")
                         .replace(b"+= 60", b"+= (2 * 60) / 2"), shared),
    ):
        image, init = check(base, name, source, linked)
        reference, creation = check(base, name + "Literal", direct, False)
        assert (image.runtime, init) == (reference.runtime, creation)
    if linked:
        trial(base / "wrong-amount", "Incorrect folded write", STORED,
              fault=wrong_amount, reject=True)

    # Multiplying by zero must not erase the failure or the static exception.
    partial = b"""contract Partial {
  state amount: Nat
  external subtract() { amount = 0 * (3 - 4) }
  external divide() { amount = 0 * (9 / 0) }
}
"""
    image, _ = check(base, "Partial", partial, linked)
    assert sum(op == 0x57 for _, op in ops(image.runtime, min(image.starts))) == 2
    for expr in (b"0 * (3 - 4)", b"0 * (9 / 0)"):
        raw = STORED.replace(b"(2^256 + 42) - 2^256", expr)
        try:
            initial(parse(raw)["ast"]["contract"])
        except ValueError as err:
            assert "initializer" in str(err)
        else:
            raise AssertionError("accepted partial constructor expression")


def main(linked):
    WORK.mkdir(exist_ok=True)
    # The absence of a known lowering cannot authorize dropping a guard.
    x, y, z = ("arg", 0), ("arg", 1), ("arg", 2)
    for t in [("div", ("mul", x, y), z), ("div", ("add", x, y), z),
              ("div", ("add", ("add", x, y), z), ("lit", 2))]:
        assert list(storage_bounds(t, [])) == [("le", t, ("lit", MAX))]
    assert not list(storage_bounds(("add", ("sub", x, y), y), []))
    assert not list(storage_bounds(("add", y, ("sub", x, y)), []))
    raw = sample("Count")
    explicit = raw.replace(b"uint256", b"UInt").replace(
        b"total += n", b"total += n let room = 2^256 - 1 - (total + n)")
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        constants(base, linked)
        conditional(base, linked)
        image, init = check(base, "Count", raw, linked)
        code = image.runtime
        body = [op for _, op in ops(code, image.starts[1])]
        assert len(code) <= 62 and len(init) <= 75
        assert body.count(0x35) == 1 and 0x19 in body and 0x7f not in body
        alt, alt_init = check(base, "Explicit", explicit, False)
        assert (init, code) == (alt_init, alt.runtime)
        if linked:
            trial(base / "static", "Overflow without static exception", raw,
                  fault=bypass_static, reject=True, reason="unsolved goals")
            trial(base / "reverse", "Incorrect overflow comparison", raw,
                  fault=flip_comparison, reject=True)
        for name, effect in [
            ("Refund", b"total += n total -= n"),
            ("Guarded", b"if n < 8 { total += n }"),
            ("Average", b"total = (total + n) / 2"),
            ("Scale", b"total = n * 3"),
            ("Rate", b"total = n * 3 / 5"),
        ]:
            candidate, _ = check(base, name, raw.replace(b"total += n", effect), linked)
            if name in ("Rate", "Average", "Refund"):
                assert len(candidate.runtime) <= {"Rate": 66, "Average": 72, "Refund": 59}[name]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay certificates and corruptions")
    main(parser.parse_args().linked)
