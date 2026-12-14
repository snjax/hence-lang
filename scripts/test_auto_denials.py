"""Check early exits, original error priority and unauthorized guard permutations."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from test_auto import ROOT, WORK, parse, sample, trial

sys.path.insert(0, str(ROOT))
from backend.auto import compile_ast
from backend.auto_guards import early_checks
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


def main():
    policy()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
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
        early = trial(folder/"edited", "Same payload, renamed state and method",
                      QUOTA.replace(b"Limit(requested)", b"Limit(n)")
                      .replace(b"supply", b"budget").replace(b"take(", b"release("))
        assert early.runtime.index(b"\x57", early.starts[0]) < early.runtime.index(b"\x54", early.starts[0])
        assert original.runtime.index(b"\x54", original.starts[0]) < original.runtime.index(b"\x57", original.starts[0])
        trial(folder/"access", "Boolean and caller payload", ACCESS)
        trial(folder/"original", "Authorization and events", sample("Authority"))


if __name__ == "__main__":
    main()
