"""Kernel checks over edited address/bool methods and malformed width gates."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, sample, trial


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
