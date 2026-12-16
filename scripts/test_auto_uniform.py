"""Shared minimum calldata gates and a malformed runtime replayed independently in Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, trial
from test_auto_grouped import controls
from backend import auto_compact


# Both methods accept two ABI words, but they have different padding obligations.
TYPED = b"""contract Modes {
  external pure input(enabled: bool, value: Nat) = value
  external pure account(owner: address, n: Nat) = owner
}"""


WORD = b"""contract SameSlot {
  external view bucket(a: Nat, b: Nat) = b / 256
  external view amount(a: Nat, b: Nat) = b
}"""

SCALE = WORD.replace(b"= b\n}", b"= b / 11\n}")
# Additional work in the first handler makes keeping the literal shared
# cheaper on the worst path, even though it is used in only one handler.
SHARED = SCALE.replace(b"b / 256", b"b / 256 + 1")


# These inputs exercise all three places a shift can follow the value test.
# high bit set, at least one even tag and distinct unhoistable handlers
HIGH = b"""contract Signals {
  external view value(x: Nat) = x
  external view rate(x: Nat) = 7
}"""

# Both selectors odd with bit 31 clear, shared argument.
ODD = b"""contract Signals {
  external view price(x: Nat) = x
  external view spot(x: Nat) = x / 2
}"""

# Mixed widths bypass the common size gate.
MIXED = ODD.replace(b"spot(x: Nat) = x / 2", b"spot() = 33")


def wrong_shift(image):
    # Change the inferred dispatch rule and its instruction at once.
    # The prefix still parses and its positions are unchanged. Only the
    # compatibility test against the actual ABI can rule out this switch.
    code = bytearray(image.runtime)
    at = 11 + len(image.preload) if image.uniform else 6
    assert code[at] in (0x1b, 0x1c)
    code[at] = 0x1c if code[at] == 0x1b else 0x1b
    image.runtime = bytes(code)


def redirect(image):
    # Change the common load to a different, still in-bounds argument.
    assert image.preload == bytes.fromhex("602435")
    image.runtime = b"\x60\x04" + image.runtime[2:]


def alter_literal(image):
    assert image.preload == bytes.fromhex("600b602435")
    image.runtime = b"\x60\x0c" + image.runtime[2:]


def copy_literal(image):
    # DUP1 reads the local literal instead of the argument below the selector.
    at = image.starts[1]
    assert image.runtime[at:at+3] == bytes.fromhex("600b82")
    image.runtime = image.runtime[:at+2] + b"\x80" + image.runtime[at+3:]


def keep_selector(image):
    # DUP1 copies the selected tag instead of exposing the common operand.
    at = image.starts[0]
    assert image.runtime[at] == 0x50
    image.runtime = image.runtime[:at] + b"\x80" + image.runtime[at+1:]


def shrink(image):
    code = bytearray(image.runtime)
    assert code[5:8] == bytes.fromhex("604436")
    code[6] -= 1
    image.runtime = bytes(code)


def order_controls():
    # One nonzero selector byte makes the second method cheaper to call
    # even though its body is longer. Explicit ordering still takes priority.
    bodies = [bytes.fromhex("6004355f52595ff3"), bytes.fromhex("60043560081c5f52595ff3")]

    def run(tags, order, *, balance=True):
        code, entries, _ = auto_compact.make(
            tags, [1, 1], lambda k, *_: bodies[k], order=order,
            grouped=True, fused=True, masked=True, preload=True, balance=balance)
        return entries.index(min(entries)), len(code)

    assert run([0x01010101, 1], [1, 0])[0] == 1
    assert run([0x01010101, 1], [1, 0], balance=False)[0] == 0
    assert run([0x01010101, 0x02020202], [0, 1])[0] == 0
    # The terminal comparison must reject padded calldata.
    assert run([0x01010100, 0x02020202], [0, 1])[0] == 1


def main():
    controls()
    order_controls()
    for sizes, tags in (([0, 0], [1, 2]), ([1, 2], [1, 2]), ([1, 1], [0, 2]), ([1, 1], [1, 256])):
        try:
            auto_compact.make(tags, sizes, lambda *_: b"\0", grouped=True, fused=True, masked=True)
        except ValueError as exc:
            assert "masked group" in str(exc)
        else:
            raise AssertionError((sizes, tags))
    for count in range(2, 9):
        tags = [0x01000100 + i for i in range(count)]
        code, entries, starts = auto_compact.make(
            tags, [7]*count, lambda *_: b"\0", grouped=True, fused=True, masked=True)
        assert entries == starts and min(entries) == 13 + 10*count - 1
        assert code[6] == 228 and code[code[min(entries)-2]:][:4] == bytes.fromhex("5b5f5ffd")
    # Never reuse an operand from a different position or across a jump.
    for other in ("60043500", "602435600857", "602435600156"):
        rt, _, _ = auto_compact.make([1, 2], [2, 2],
            lambda k, *_: bytes.fromhex("60243500" if k else other),
            grouped=True, fused=True, masked=True, preload=True)
        assert rt[0] == 0x5f
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)
        for raw, label, at, op in ((HIGH, "high", 11, 0x1c), (ODD, "odd", 11, 0x1b),
                                   (MIXED, "mixed", 6, 0x1b)):
            image = trial(root/label, f"Shifted selector {label}", raw)
            assert bool(image.preload) == (label == "odd")
            assert image.runtime[at+len(image.preload)] == op
            trial(root/("bad_"+label), f"Wrong shift {label}", raw, fault=wrong_shift,
                  reject=True, reason="decide")
        trial(root/"kept", "Stale selector used as argument", WORD, fault=keep_selector, reject=True)
        candidate = trial(root/"uniform", "Common gate with heterogeneous types", TYPED)
        original = trial(root/"fused", "Per-method gates", TYPED, router="fused")
        assert candidate.uniform and len(candidate.runtime) == len(original.runtime) - 7
        trial(root/"changed", "Corrupted common calldata threshold", TYPED, fault=shrink,
              reject=True, reason="decide")
        local = trial(root/"local", "Literal deferred into taken branch", SCALE)
        assert local.preload == bytes.fromhex("602435") and local.terminal == 0
        trial(root/"wrong_local", "Wrong shared word", SCALE, fault=copy_literal, reject=True)
        for suffix, raw, fault in (("word", WORD, redirect), ("scale", SHARED, alter_literal)):
            image = trial(root/suffix, f"Shared operand {suffix}", raw)
            assert image.preload and image.runtime[image.starts[0]] == 0x50
            trial(root/("wrong_"+suffix), f"Changed {suffix}", raw, fault=fault, reject=True)


if __name__ == "__main__":
    main()
