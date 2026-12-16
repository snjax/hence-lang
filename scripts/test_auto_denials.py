"""Check early exits, original error priority and unauthorized guard permutations."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from test_auto import ROOT, WORK, parse, sample, trial

sys.path.insert(0, str(ROOT))
from backend.auto import compile_ast
from backend.auto_guards import bounded_sums, early_checks, preflight
from auto_proof import opcodes
from scripts.auto_ast import Notice


FIRST = b"require n <= supply else Limit(n)"
SECOND = b"require n <= requested else Limit(requested)"
QUOTA = b"""
contract Release {
  state supply: Nat
  error Limit(Nat)
  constructor() { supply = 407 }
  external take(n: Nat, requested: Nat) {
    """ + FIRST + b"""
    """ + SECOND + b"""
    supply -= n
  }
}
"""
CASH = b"""
contract Payout {
  state vault: Nat
  error Low(Nat, Nat)
  error Zero()
  constructor() { vault = 420 }
  external payout(n: Nat) {
    require n <= vault else Low(n, vault)
    require n != 0 else Zero()
    vault -= n
  }
}
"""
ACCESS = b"""
contract Access {
  state holder: address
  error Locked(address)
  external accept(next: address, frozen: bool) {
    require msg.sender == holder else Locked(msg.sender)
    require frozen != true else Locked(msg.sender)
    require next != zero
    holder = next
  }
}
"""


def policy():
    n, x, y = ("arg", 0), ("arg", 1), ("scalar", "stored")
    error = Notice("Refused", ("uint",), (n,))
    different = Notice("Refused", ("uint",), (x,))
    heavy = Notice("Refused", ("uint",), (y,))
    first, second = ("le", n, y), ("le", n, x)
    slots = {"stored": 0}
    for a, b in ((None, None), (error, error)):
        assert early_checks({first: a, second: b}, slots) == [second, first]
    for a, b in ((None, error), (error, None), (error, different), (heavy, heavy)):
        assert early_checks({first: a, second: b}, slots) == [first, second]
    for barrier in (("lt", n, ("sub", x, y)), ("lt", ("div", x, y), n)):
        checks = {first: None, barrier: None, second: None}
        assert early_checks(checks, slots) == list(checks)
    assert early_checks({first: None, second: None}, {}) == [first, second]
    for positive in (("lt", ("lit", 0), n), ("ne", n, ("lit", 0)), ("ne", ("lit", 0), n)):
        # For n=0 each bound holds, including the boundary where the
        # source and any of the other balances are zero themselves.
        more = ("le", n, ("scalar", "other"))
        for left, right in ((heavy, error), (None, error), (error, None)):
            checks = {first: left, more: None, positive: right}
            assert early_checks(checks, slots | {"other": 1}) == [positive, first, more]
        for sensitive in (("lt", n, y), ("le", y, n), ("le", x, y), ("eq", n, y)):
            checks = {sensitive: heavy, positive: error}
            assert early_checks(checks, slots) == list(checks)

    cap = ("le", n, ("sub", ("lit", 71), y))
    limit = ("le", n, ("lit", 71))
    assert preflight({cap: None}, [(71,)]) == {cap: None}
    assert list(preflight({cap: None}, [(72,)])) == [limit, cap]
    strict = ("lt", *cap[1:])
    assert list(preflight({strict: None}, [(71,)])) == [("le", n, ("lit", 70)), strict]
    many = {("le", n, ("sub", ("lit", k), y)): None for k in range(4)}
    assert preflight(many, [(72,)]) == many
    # A guard cannot establish the safety of the sum used to test itself.
    # Check both operand orders and keep partial or wrapping inputs intact.
    entry = ("le", y, ("lit", 71))
    for value in (("add", y, n), ("add", n, y)):
        writes = {"stored": value}
        for test in (cap, strict):
            tests = [limit, test]
            assert bounded_sums(tests, writes, [entry]) == [limit, (test[0], value, ("lit", 71))]
            assert bounded_sums(tests, writes, []) == tests
            assert bounded_sums([test, limit], writes, [entry]) == [test, limit]
            assert bounded_sums(tests, {"stored": ("add", y, x)}, [entry]) == tests
        for k, safe in ((2**255-1, True), (2**255, False)):
            c = ("lit", k)
            tests = [("le", n, c), ("le", n, ("sub", c, y))]
            assert (bounded_sums(tests, writes, [("le", y, c)]) != tests) == safe
    divisor = ("lit", 3)
    whole = ("eq", n, ("mul", divisor, ("div", n, divisor)))
    assert list(preflight({cap: None, whole: None}, [(5,)])) == [whole, cap]
    for checks in ({cap: error}, {("arg", 1): None, cap: None}, {second: error, cap: None}, {cap: None, limit: error},
                   {second: error, whole: None}, {("lt", n, ("sub", ("lit", 0), y)): None}):
        assert list(preflight(checks, [(77,)]).items()) == list(checks.items())


def boundaries(folder):
    raw = sample("affine/Batches").replace(b"10000", b"4093").replace(b"deliver(", b"submit(")
    tag = parse(raw)["selectors"][0]
    failures = {tag: [(4094,)]}
    image = trial(folder/"early", "Early ceiling with checked sum reuse", raw, failures=failures)
    assert early(image)
    ops = list(opcodes(image.runtime, image.starts[0]))
    body = ops[:ops.index(0x55)]
    assert body.count(0x01) == 1 and 0x03 not in body
    assert body.index(0x54) < body.index(0x01) < body.index(0x57, body.index(0x54))

    def wrong_limit(edited):
        # A valid first deposit of 4093 would be refused. Keep the
        # sum check and all jump offsets intact.
        start = edited.starts[0]
        old = bytes.fromhex("610ffd")
        assert edited.runtime.count(old, start) == 2
        pc = edited.runtime.index(old, start)
        edited.runtime = edited.runtime[:pc] + bytes.fromhex("610ffc") + edited.runtime[pc+3:]

    trial(folder/"wrong-cap", "Invalid early ceiling", raw, fault=wrong_limit, failures=failures,
          reject=True, reason="unsolved goals")


def early(image):
    """The body's first conditional branch precedes any SLOAD."""
    pc = image.starts[0]
    while pc < len(image.runtime):
        op = image.runtime[pc]
        if op in (0x54, 0x57):
            return op == 0x57
        pc += 1 + (op-0x5f if 0x60 <= op <= 0x7f else 0)
    raise AssertionError("expected a storage load or a branch")


def main():
    policy()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        boundaries(folder)
        original = trial(folder/"priority", "Identical selector but distinct payload", QUOTA)
        separator = b"\n    "
        swapped = QUOTA.replace(FIRST + separator + SECOND, SECOND + separator + FIRST)
        reordered = compile_ast(parse(swapped))

        # Assembly of the altered order is independently valid. Check its
        # actual bytes against the *original* source and rebuild init too.
        def wrong_order(image):
            assert image.runtime != reordered.runtime
            assert image.entries == reordered.entries and image.slots == reordered.slots
            image.runtime = reordered.runtime

        trial(folder/"mutant", "First failing payload changed", QUOTA,
              fault=wrong_order, reject=True, reason="unsolved goals")
        edited = trial(folder/"edited", "Same payload, renamed state and method",
                      QUOTA.replace(b"Limit(requested)", b"Limit(n)")
                      .replace(b"supply", b"budget").replace(b"take(", b"release("))
        assert early(edited) and not early(original)
        # Both branches carry n, at the top or directly underneath a
        # storage load. Their actual jump targets share the same trailer.
        assert b"\x5b\x81\x5b\x63" in edited.runtime
        disjoint = trial(folder/"cash", "Disjoint typed failures with storage payload", CASH)
        assert early(disjoint)

        # Both selectors are legal declarations and have identical layouts.
        # Swapping the words passes the physical block shape check. The
        # effect on which error is observed must still be rejected by Lean.
        pair = CASH.replace(b"Low(Nat, Nat)", b"Low(Nat)").replace(
            b"Low(n, vault)", b"Low(n)").replace(b"Zero()", b"Zero(Nat)", 1).replace(b"Zero()", b"Zero(n)")
        low, zero = [b"\x63" + tag.to_bytes(4, "big") for tag in parse(pair)["errorTags"]]

        def wrong_selector(image):
            assert image.runtime.count(low) == image.runtime.count(zero) == 1
            image.runtime = image.runtime.replace(zero, low)

        trial(folder/"selector", "Valid selector attached to wrong guard", pair,
              fault=wrong_selector, reject=True, reason="unsolved goals")
        trial(folder/"access", "Boolean and caller payload", ACCESS)
        trial(folder/"original", "Authorization and events", sample("Authority"))


if __name__ == "__main__":
    main()
