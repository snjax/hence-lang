"""A single binary quotient and two different guard widths, including edited bytecode."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, trial
from test_auto_branches import ops
from backend.auto_stack import wide_radices


INPUT = b"""contract Binary {
  external view assess(a: Nat, b: Nat) {
    require a <= 2^80 - 1
    require b < 2^160
    return a * b / 2^72
  }
}"""


# The strict guard exposes the update equation late in symbolic execution.
# The proof must still match the commuted sum under the division.
STRICT = b"""contract Capacity {
  state used: Nat
  invariant used < 2^128
  external consume(n: Nat) {
    require n < 2^128 - used
    used += n
    return (used + n) / 2^64
  }
}"""


def shifted(image):
    # Deliberately leave selectors, jumps and stack effects unchanged.
    code = bytearray(image.runtime)
    pc, = [i for i, op in ops(code, image.starts[0])
           if op == 0x1c and code[i-2:i] == bytes([0x60, 72])]
    code[pc-1] -= 1
    image.runtime = bytes(code)


def main():
    divisors = [0, 1, 100, 128, 256, 2**72, 2**72-1, 2**255, 2**256]
    assert wide_radices(("div", ("arg", 0), ("lit", d)) for d in divisors) == {256, 2**72, 2**255}
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        image = trial(base/"good", "Mixed inclusive and strict bounds", INPUT)
        body = [op for _, op in ops(image.runtime, image.starts[0])]
        assert body.count(0x1c) == 3 and 0x17 in body and 4 not in body
        trial(base/"bad", "Changed quotient shift", INPUT, fault=shifted, reject=True)
        trial(base/"strict", "Strict capacity and commuted numerator", STRICT)


if __name__ == "__main__":
    main()
