"""Kernel checks over edited address/bool methods and malformed width gates."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, sample, trial
from test_auto_branches import ops


TOTALS = b"""
contract Totals {
  external pure sum(x: Nat, y: Nat) = x + y
  external pure twice(x: Nat) = x + x
}
"""


def wrong_limit(image):
    # Keep the ABI, layout, arity and stack height intact.
    pc = next(pc for pc, op in ops(image.runtime, image.starts[0]) if op == 0x19)
    image.runtime = image.runtime[:pc] + b"\x15" + image.runtime[pc+1:]


PICK = b"""
contract Pick {
  external pure active(ignore: address, flag: bool) = flag
}
"""
# 0xfb410500 needs the explicit four-byte length check.
LINEAR = b"""
contract Pick {
  external pure read36(flag: bool, destination: address) = destination
}
"""
MIXED = b"""
contract MixedArgs {
  state count: Nat
  state lead: address
  external pure echo(a: address, b: bool, x: Nat, q: bool, r: address, s: address, t: bool) = b
  external view current() = lead
  external bump(key: address, next: Nat) {
    require msg.sender == key
    lead = key
    count = next
    return key
  }
  external view myself() = msg.sender
}
"""


def corrupt(offset, before, after):
    def mutate(image):
        code = bytearray(image.runtime)
        where = image.starts[0] + offset
        assert code[where] == before
        code[where] = after
        image.runtime = bytes(code)
    return mutate


def main():
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)
        image = trial(root / "sums", "Full-width sums at the ABI boundary", TOTALS)
        body = [op for _, op in ops(image.runtime, min(image.starts))]
        assert body.count(0x19) == 2 and 0x7f not in body
        trial(root / "wrong-limit", "Changed ABI word limit", TOTALS, fault=wrong_limit, reject=True)
        trial(root / "pick", "Unused address and bool result", PICK)
        for label, fault in (
            ("unused", corrupt(4, 160, 161)),
            ("boolean", corrupt(13, 1, 2)),
            ("offset", corrupt(10, 36, 4)),
        ):
            trial(root / label, label, PICK, fault=fault, reject=True, reason="screens")
        image = trial(root / "linear", "Zero suffix in selector", LINEAR)
        assert image.mode == "linear", image.mode
        identity = b"contract Identity { external view who() = msg.sender }"
        trial(root / "caller", "Direct caller", identity)
        trial(root / "zero", "Sender replaced by zero", identity,
              fault=corrupt(0, 0x33, 0x5f), reject=True)
        trial(root / "mixed", "Mixed widths and slots", MIXED)
        trial(root / "authority", "Handover and typed denials", sample("Authority"))


if __name__ == "__main__":
    main()
